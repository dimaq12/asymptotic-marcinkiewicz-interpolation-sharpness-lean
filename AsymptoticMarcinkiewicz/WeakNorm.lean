import Mathlib

/-!
# Weak Lebesgue quasi-norms and their asymptotic versions

The tail `μ {‖f‖ > t}`, the function `t ↦ t * μ {‖f‖ > t} ^ (1 / p)`, its supremum (the weak
quasi-norm) and its lower and upper limits as `t → 0` and as `t → ∞`. All quantities take values in
`[0, ∞]`. The truncations of a function at a height are estimated in terms of the tail.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

variable {X E : Type*} [MeasurableSpace X]

/-- The measure of the set where `f` exceeds the level `t`. -/
noncomputable def tail [ENorm E] (μ : Measure X) (f : X → E) (t : ℝ) : ℝ≥0∞ :=
  μ {x | ENNReal.ofReal t < ‖f x‖ₑ}

/-- The function `t ↦ t * μ {‖f‖ > t} ^ (1 / p)`. -/
noncomputable def weakFun [ENorm E] (p : ℝ) (μ : Measure X) (f : X → E) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t * tail μ f t ^ (1 / p)

/-- The quasi-norm of weak `L^p`, for finite `p`. -/
noncomputable def weakNorm [ENorm E] (p : ℝ) (μ : Measure X) (f : X → E) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, weakFun p μ f t

/-- The two ends of the half-line of levels. -/
inductive Endpoint
  | zero
  | infty

/-- The filter of an end: `t → 0` with `t > 0`, or `t → ∞`. -/
def Endpoint.filter : Endpoint → Filter ℝ
  | .zero => 𝓝[>] 0
  | .infty => atTop

/-- The lower limit of `t * μ {‖f‖ > t} ^ (1 / p)` at an end. -/
noncomputable def lowerLimit [ENorm E] (p : ℝ) (ω : Endpoint) (μ : Measure X) (f : X → E) : ℝ≥0∞ :=
  liminf (weakFun p μ f) ω.filter

/-- The upper limit of `t * μ {‖f‖ > t} ^ (1 / p)` at an end. -/
noncomputable def upperLimit [ENorm E] (p : ℝ) (ω : Endpoint) (μ : Measure X) (f : X → E) : ℝ≥0∞ :=
  limsup (weakFun p μ f) ω.filter

instance neBot_filter (ω : Endpoint) : ω.filter.NeBot := by
  cases ω
  · exact inferInstanceAs (𝓝[>] (0 : ℝ)).NeBot
  · exact inferInstanceAs (atTop : Filter ℝ).NeBot

theorem Endpoint.eventually_pos (ω : Endpoint) : ∀ᶠ t in ω.filter, 0 < t := by
  cases ω
  · exact self_mem_nhdsWithin
  · exact eventually_gt_atTop 0

theorem Endpoint.tendsto_mul (ω : Endpoint) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => c * t) ω.filter ω.filter := by
  cases ω
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) := (continuous_const_mul c).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hc ht
  · exact tendsto_id.const_mul_atTop hc

section
variable [ENorm E] {p : ℝ} {μ : Measure X} {f : X → E}

theorem weakFun_le_weakNorm {t : ℝ} (ht : 0 < t) : weakFun p μ f t ≤ weakNorm p μ f :=
  le_iSup₂ (f := fun t (_ : 0 < t) => weakFun p μ f t) t ht

theorem lowerLimit_le_upperLimit (ω : Endpoint) : lowerLimit p ω μ f ≤ upperLimit p ω μ f :=
  liminf_le_limsup

theorem upperLimit_le_weakNorm (ω : Endpoint) : upperLimit p ω μ f ≤ weakNorm p μ f :=
  limsup_le_of_le (by isBoundedDefault)
    (ω.eventually_pos.mono fun _ ht => weakFun_le_weakNorm ht)

theorem tail_antitone : Antitone (tail μ f) := fun _ _ h =>
  measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans_lt hx

/-- A bound for `t * μ {‖f‖ > t} ^ (1 / p)` as a bound for the tail. -/
theorem tail_le_of_weakFun_le (hp : 0 < p) {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l)
    (h : weakFun p μ f t ≤ ENNReal.ofReal l) :
    tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * l ^ p) := by
  have h1 : tail μ f t ^ (1 / p) ≤ ENNReal.ofReal (l / t) := by
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (by simp [ht]) (by simp), mul_comm]
    exact h
  have h2 := ENNReal.rpow_le_rpow h1 hp.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.div_rpow hl ht.le] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Real.rpow_neg ht.le]
  ring_nf

theorem weakFun_le_of_tail_le (hp : 0 < p) {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (h : tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * z)) :
    weakFun p μ f t ≤ ENNReal.ofReal (z ^ (1 / p)) := by
  have h1 := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hz, ← Real.rpow_mul ht.le] at h1
  refine (mul_le_mul_right h1 (ENNReal.ofReal t)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul ht.le, ← mul_assoc, show -p * (1 / p) = -1 by field_simp,
    Real.rpow_neg_one, mul_inv_cancel₀ ht.ne', one_mul]

end

/-! ### Two elementary integrals -/

theorem lintegral_Ioc_rpow {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ∫⁻ t in Ioc 0 b, ENNReal.ofReal (t ^ (s - 1)) = ENNReal.ofReal (b ^ s / s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hs.ne']
  · have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (r := s - 1) (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at this
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Real.rpow_nonneg ht.1.le _

theorem lintegral_Ioi_rpow {b s : ℝ} (hb : 0 < b) (hs : s < 0) :
    ∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (s - 1)) = ENNReal.ofReal (b ^ s / (-s)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hb]
    congr 1
    rw [sub_add_cancel, neg_div, div_neg]
  · exact integrableOn_Ioi_rpow_of_lt (by linarith) hb
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      Real.rpow_nonneg (hb.trans ht).le _

/-! ### Truncations -/

section
variable [NormedAddCommGroup E]

/-- The part of `f` above the height `a`. -/
noncomputable def high (a : ℝ) (f : X → E) : X → E := {x | ENNReal.ofReal a < ‖f x‖ₑ}.indicator f

/-- The part of `f` below the height `a`. -/
noncomputable def low (a : ℝ) (f : X → E) : X → E := {x | ENNReal.ofReal a < ‖f x‖ₑ}ᶜ.indicator f

omit [MeasurableSpace X] in
theorem high_add_low (a : ℝ) (f : X → E) : high a f + low a f = f := indicator_self_add_compl _ _

variable {μ : Measure X} {f : X → E}

theorem aestronglyMeasurable_high (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    AEStronglyMeasurable (high a f) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.eNorm)

theorem aestronglyMeasurable_low (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    AEStronglyMeasurable (low a f) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.eNorm).compl

omit [MeasurableSpace X] in
theorem enorm_high (a : ℝ) (f : X → E) (x : X) :
    ‖high a f x‖ₑ = if ENNReal.ofReal a < ‖f x‖ₑ then ‖f x‖ₑ else 0 := by
  by_cases h : ENNReal.ofReal a < ‖f x‖ₑ <;> simp [high, indicator, h]

omit [MeasurableSpace X] in
theorem enorm_low (a : ℝ) (f : X → E) (x : X) :
    ‖low a f x‖ₑ = if ENNReal.ofReal a < ‖f x‖ₑ then 0 else ‖f x‖ₑ := by
  by_cases h : ENNReal.ofReal a < ‖f x‖ₑ <;> simp [low, indicator, h]

theorem tail_high_le (a t : ℝ) : tail μ (high a f) t ≤ tail μ f (max a t) := by
  refine measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq, enorm_high] at hx ⊢
  split_ifs at hx with h
  · rcases max_cases a t with ⟨e, _⟩ | ⟨e, _⟩ <;> rwa [e]
  · simp at hx

theorem tail_low_le (a t : ℝ) : tail μ (low a f) t ≤ tail μ f t := by
  refine measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq, enorm_low] at hx ⊢
  split_ifs at hx with h
  · simp at hx
  · exact hx

theorem tail_low_eq_zero {a t : ℝ} (h : a ≤ t) : tail μ (low a f) t = 0 := by
  rw [tail, show {x | ENNReal.ofReal t < ‖low a f x‖ₑ} = ∅ from ?_, measure_empty]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  simp only [mem_ofPred_eq, enorm_low] at hx
  split_ifs at hx with h'
  · simp at hx
  · exact h' ((ENNReal.ofReal_le_ofReal h).trans_lt hx)

/-- The formula for the integral of a power in terms of the tail. -/
theorem lintegral_enorm_rpow (hf : AEStronglyMeasurable f μ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ‖f x‖ₑ ^ s ∂μ =
      ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ), tail μ f t * ENNReal.ofReal (t ^ (s - 1)) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => ‖f x‖)
    (Eventually.of_forall fun _ => norm_nonneg _) hf.norm.aemeasurable hs
  calc ∫⁻ x, ‖f x‖ₑ ^ s ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ s) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le, ofReal_norm]
    _ = _ := by
        rw [h]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        simp only [tail]
        congr 3
        ext x
        rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]

/-- The estimate of the part above the height `a`, with a second parameter `b`. -/
theorem lintegral_high_le (hf : AEStronglyMeasurable f μ) {q p a b l n : ℝ} (hq : 0 < q)
    (hqp : q < p) (hb : 0 < b) (hl : 0 ≤ l) (hn : 0 ≤ n)
    (ha : tail μ f a ≤ ENNReal.ofReal l)
    (h : ∀ t, b < t → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * n)) :
    ∫⁻ x, ‖high a f x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (b ^ q * l + q / (p - q) * b ^ (q - p) * n) := by
  have hpq : 0 < p - q := by linarith
  rw [lintegral_enorm_rpow (aestronglyMeasurable_high hf a) hq,
    ← Ioc_union_Ioi_eq_Ioi hb.le]
  have h1 : ∫⁻ t in Ioc 0 b, tail μ (high a f) t * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (l * (b ^ q / q)) := by
    rw [ENNReal.ofReal_mul hl, ← lintegral_Ioc_rpow hb hq, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun t => mul_le_mul_left ?_ _
    exact ((tail_high_le a t).trans (tail_antitone (le_max_left _ _))).trans ha
  have h2 : ∫⁻ t in Ioi b, tail μ (high a f) t * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (n * (b ^ (q - p) / (p - q))) := by
    rw [show p - q = -(q - p) by ring, ENNReal.ofReal_mul hn,
      ← lintegral_Ioi_rpow hb (by linarith), ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : b < t) => ?_
    have ht0 := hb.trans ht
    refine (mul_le_mul_left (((tail_high_le a t).trans
      (tail_antitone (le_max_right _ _))).trans (h t ht)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hn]
    congr 1
    rw [show q - p - 1 = -p + (q - 1) by ring, Real.rpow_add ht0]
    ring
  refine (mul_le_mul_right ((lintegral_union_le _ _ _).trans (add_le_add h1 h2)) _).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq.le]
  congr 1
  field_simp

/-- The estimate of the part below the height `a`. -/
theorem lintegral_low_le (hf : AEStronglyMeasurable f μ) {p r a n : ℝ} (hp : 0 < p)
    (hpr : p < r) (ha : 0 < a) (hn : 0 ≤ n)
    (h : ∀ t, 0 < t → t < a → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * n)) :
    ∫⁻ x, ‖low a f x‖ₑ ^ r ∂μ ≤ ENNReal.ofReal (r / (r - p) * a ^ (r - p) * n) := by
  have hr : 0 < r := hp.trans hpr
  have hpr' : 0 < r - p := by linarith
  rw [lintegral_enorm_rpow (aestronglyMeasurable_low hf a) hr, ← Ioc_union_Ioi_eq_Ioi ha.le]
  have h1 : ∫⁻ t in Ioc 0 a, tail μ (low a f) t * ENNReal.ofReal (t ^ (r - 1)) ≤
      ENNReal.ofReal (n * (a ^ (r - p) / (r - p))) := by
    rw [ENNReal.ofReal_mul hn, ← lintegral_Ioc_rpow ha hpr', ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rcases ht.2.lt_or_eq with hta | hta
    · refine (mul_le_mul_left ((tail_low_le a t).trans (h t ht.1 hta)) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by have := ht.1; positivity), ← ENNReal.ofReal_mul hn]
      congr 1
      rw [show r - p - 1 = -p + (r - 1) by ring, Real.rpow_add ht.1]
      ring
    · rw [tail_low_eq_zero hta.ge, zero_mul]
      exact zero_le
  have h2 : ∫⁻ t in Ioi a, tail μ (low a f) t * ENNReal.ofReal (t ^ (r - 1)) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
      (fun t (ht : a < t) => by simp only [tail_low_eq_zero ht.le, zero_mul]), lintegral_zero]
  refine (mul_le_mul_right ((lintegral_union_le _ _ _).trans (add_le_add h1 h2.le)) _).trans
    (le_of_eq ?_)
  rw [add_zero, ← ENNReal.ofReal_mul hr.le]
  congr 1
  field_simp

end

end AsymptoticMarcinkiewicz
