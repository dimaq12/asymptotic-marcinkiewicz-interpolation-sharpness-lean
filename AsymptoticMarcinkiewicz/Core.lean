import AsymptoticMarcinkiewicz.WeakNorm

/-!
# From a bound for truncations to bounds for the asymptotic quantities

The hypothesis `SplitBound` expresses what the weak type estimates at two exponents give for the
tail of an operator applied to `f`, if `f` is cut at an arbitrary height. From this alone we deduce
the bounds for the lower limit, the upper limit and the supremum.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

/-- The exponent `(p - q) (r - p) / (p (r - q))`, which is `(p - q) / p` for `r = ∞`. -/
noncomputable def theta (q p : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ∞ then (p - q) / p else (p - q) * (r.toReal - p) / (p * (r.toReal - q))

/-- The factor in the constant which depends on the exponents and on the weak type bounds. -/
noncomputable def splitConst (q p : ℝ) (r : ℝ≥0∞) (Mq Mr : ℝ) : ℝ :=
  if r = ∞ then Mq ^ q * (p / (p - q)) * max 1 Mr ^ (p - q)
  else Mq ^ q * (p / (p - q)) + Mr ^ r.toReal * (r.toReal / (r.toReal - p))

section exponents
variable {q p : ℝ} {r : ℝ≥0∞}

theorem lt_toReal (hr : ENNReal.ofReal p < r) (h : r ≠ ∞) : p < r.toReal := by
  by_contra hc
  exact absurd hr (not_lt.2 ((ENNReal.ofReal_toReal h).symm.trans_le
    (ENNReal.ofReal_le_ofReal (not_lt.1 hc))))

theorem theta_pos (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) : 0 < theta q p r := by
  have hp := hq.trans hqp
  unfold theta
  split_ifs with h
  · exact div_pos (by linarith) hp
  · have := lt_toReal hr h
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hp (by linarith))

theorem theta_lt_one (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) : theta q p r < 1 := by
  have hp := hq.trans hqp
  unfold theta
  split_ifs with h
  · rw [div_lt_one hp]; linarith
  · have := lt_toReal hr h
    rw [div_lt_one (mul_pos hp (by linarith))]
    nlinarith [mul_pos hq (sub_pos.2 this), mul_pos hp (sub_pos.2 hqp)]

theorem splitConst_nonneg (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) {Mq Mr : ℝ}
    (hMq : 0 ≤ Mq) (hMr : 0 ≤ Mr) : 0 ≤ splitConst q p r Mq Mr := by
  have hp := hq.trans hqp
  have hpq := sub_pos.2 hqp
  unfold splitConst
  split_ifs with h
  · positivity
  · have := sub_pos.2 (lt_toReal hr h)
    positivity

end exponents

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [ENorm F]

/-- The tail of `g` at the height `Λ t` is controlled by the two parts of `f` cut at any height `a`,
where in the case `r = ∞` the height has to satisfy `Mr * a ≤ t`. -/
def SplitBound (q : ℝ) (r : ℝ≥0∞) (Mq Mr Λ : ℝ) (μ : Measure X) (f : X → E) (ν : Measure Y)
    (g : Y → F) : Prop :=
  ∀ a t : ℝ, 0 < a → 0 < t → (r = ∞ → Mr * a ≤ t) →
    tail ν g (Λ * t) ≤ ENNReal.ofReal ((Mq / t) ^ q) * ∫⁻ x, ‖high a f x‖ₑ ^ q ∂μ +
      if r = ∞ then 0 else
        ENNReal.ofReal ((Mr / t) ^ r.toReal) * ∫⁻ x, ‖low a f x‖ₑ ^ r.toReal ∂μ

variable {q p : ℝ} {r : ℝ≥0∞} {Mq Mr Λ : ℝ} {μ : Measure X} {f : X → E} {ν : Measure Y} {g : Y → F}

theorem SplitBound.apply (h : SplitBound q r Mq Mr Λ μ f ν g) (hMq : 0 ≤ Mq) (hMr : 0 ≤ Mr)
    {a t H W : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : r = ∞ → Mr * a ≤ t) (hH0 : 0 ≤ H)
    (hW0 : 0 ≤ W) (hH : ∫⁻ x, ‖high a f x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal H)
    (hW : r ≠ ∞ → ∫⁻ x, ‖low a f x‖ₑ ^ r.toReal ∂μ ≤ ENNReal.ofReal W) :
    tail ν g (Λ * t) ≤
      ENNReal.ofReal ((Mq / t) ^ q * H + if r = ∞ then 0 else (Mr / t) ^ r.toReal * W) := by
  refine (h a t ha ht hat).trans ?_
  have h1 : 0 ≤ (Mq / t) ^ q := by positivity
  have h2 : 0 ≤ (Mr / t) ^ r.toReal := by positivity
  by_cases hr : r = ∞
  · simp only [hr, ite_true, add_zero]
    rw [ENNReal.ofReal_mul h1]
    exact mul_le_mul_right hH _
  · simp only [hr, ite_false]
    rw [ENNReal.ofReal_add (mul_nonneg h1 hH0) (mul_nonneg h2 hW0), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_mul h2]
    exact add_le_add (mul_le_mul_right hH _) (mul_le_mul_right (hW hr) _)

theorem weakFun_mul_le (hp : 0 < p) (hΛ : 0 < Λ) {t Z : ℝ} (ht : 0 < t) (hZ : 0 ≤ Z)
    (h : tail ν g (Λ * t) ≤ ENNReal.ofReal (t ^ (-p) * Z)) :
    weakFun p ν g (Λ * t) ≤ ENNReal.ofReal (Λ * Z ^ (1 / p)) := by
  have h1 : t ^ (-p) * Z = (Λ * t) ^ (-p) * (Λ ^ p * Z) := by
    rw [Real.mul_rpow hΛ.le ht.le, Real.rpow_neg hΛ.le]
    have : Λ ^ p ≠ 0 := by positivity
    field_simp
  rw [h1] at h
  refine (weakFun_le_of_tail_le hp (by positivity) (by positivity) h).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hZ, ← Real.rpow_mul hΛ.le, mul_one_div_cancel hp.ne',
    Real.rpow_one]

/-- The computation behind the choice of the two parameters. -/
theorem balance (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) (hMq : 0 ≤ Mq)
    (hMr : 0 ≤ Mr) {l n : ℝ} (hl : 0 < l) (hln : l ≤ n) :
    ∃ α : ℝ, 0 < α ∧ (r = ∞ → Mr * α ≤ 1) ∧ ∀ t : ℝ, 0 < t →
      (Mq / t) ^ q * ((n / l * (α * t)) ^ q * ((α * t) ^ (-p) * l ^ p) +
          q / (p - q) * (n / l * (α * t)) ^ (q - p) * n ^ p) +
        (if r = ∞ then 0 else
          (Mr / t) ^ r.toReal *
            (r.toReal / (r.toReal - p) * (α * t) ^ (r.toReal - p) * n ^ p)) ≤
      t ^ (-p) * (splitConst q p r Mq Mr * (l ^ theta q p r * n ^ (1 - theta q p r)) ^ p) := by
  have hp := hq.trans hqp
  have hpq : p - q ≠ 0 := by linarith
  have hn : 0 < n := hl.trans_le hln
  have key : ∀ α t : ℝ, 0 < α → 0 < t →
      (Mq / t) ^ q * ((n / l * (α * t)) ^ q * ((α * t) ^ (-p) * l ^ p) +
          q / (p - q) * (n / l * (α * t)) ^ (q - p) * n ^ p) =
        t ^ (-p) * (Mq ^ q * (p / (p - q)) * (α ^ (q - p) * (l ^ (p - q) * n ^ q))) := by
    intro α t hα ht
    rw [Real.div_rpow hMq ht.le]
    obtain ⟨u, rfl⟩ : ∃ u, l = Real.exp u := ⟨_, (Real.exp_log hl).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v, n = Real.exp v := ⟨_, (Real.exp_log hn).symm⟩
    obtain ⟨w, rfl⟩ : ∃ w, α = Real.exp w := ⟨_, (Real.exp_log hα).symm⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = Real.exp s := ⟨_, (Real.exp_log ht).symm⟩
    simp only [← Real.exp_sub, ← Real.exp_add, ← Real.exp_mul]
    set W := w * (q - p) + (u * (p - q) + v * q) with hW
    have e1 : Real.exp ((v - u + (w + s)) * q + ((w + s) * -p + u * p)) =
        Real.exp (s * q) * (Real.exp (s * -p) * Real.exp W) := by
      simp only [← Real.exp_add]; congr 1; rw [hW]; ring
    have e2 : Real.exp ((v - u + (w + s)) * (q - p)) * Real.exp (v * p) =
        Real.exp (s * q) * (Real.exp (s * -p) * Real.exp W) := by
      simp only [← Real.exp_add]; congr 1; rw [hW]; ring
    have h5 : ∀ k Z : ℝ, Mq ^ q / Real.exp (s * q) *
        (Real.exp (s * q) * Z + k * (Real.exp (s * q) * Z)) = Mq ^ q * (1 + k) * Z := by
      intro k Z
      have := (Real.exp_pos (s * q)).ne'
      field_simp
    have h6 : 1 + q / (p - q) = p / (p - q) := by field_simp; ring
    rw [e1, mul_assoc (q / (p - q)), e2, h5, h6]
    ring
  by_cases h : r = ∞
  · have hm : 0 < max 1 Mr := lt_max_of_lt_left one_pos
    refine ⟨(max 1 Mr)⁻¹, by positivity, fun _ => ?_, fun t ht => le_of_eq ?_⟩
    · rw [← div_eq_mul_inv, div_le_one hm]; exact le_max_right _ _
    · rw [key _ t (by positivity) ht]
      simp only [splitConst, theta, h, ite_true, add_zero]
      rw [Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, neg_sub,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le, ← Real.rpow_mul hn.le,
        div_mul_cancel₀ _ hp.ne', show (1 - (p - q) / p) * p = q by field_simp; ring]
      ring
  · have hrp := lt_toReal hr h
    set R := r.toReal
    have h1 : R - q ≠ 0 := by linarith
    refine ⟨(l / n) ^ ((p - q) / (R - q)), by positivity, fun h' => absurd h' h,
      fun t ht => le_of_eq ?_⟩
    rw [key _ t (by positivity) ht]
    simp only [splitConst, theta, h, ite_false]
    rw [Real.div_rpow hMr ht.le]
    obtain ⟨u, rfl⟩ : ∃ u, l = Real.exp u := ⟨_, (Real.exp_log hl).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v, n = Real.exp v := ⟨_, (Real.exp_log hn).symm⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = Real.exp s := ⟨_, (Real.exp_log ht).symm⟩
    simp only [← Real.exp_sub, ← Real.exp_add, ← Real.exp_mul]
    set Θ := (u * ((p - q) * (R - p) / (p * (R - q))) +
      v * (1 - (p - q) * (R - p) / (p * (R - q)))) * p with hΘ
    have e1 : (u - v) * ((p - q) / (R - q)) * (q - p) + (u * (p - q) + v * q) = Θ := by
      rw [hΘ]; field_simp; ring
    have e2 : Real.exp (((u - v) * ((p - q) / (R - q)) + s) * (R - p)) * Real.exp (v * p) =
        Real.exp (s * R) * (Real.exp (s * -p) * Real.exp Θ) := by
      simp only [← Real.exp_add]; congr 1; rw [hΘ]; field_simp; ring
    have h5 : ∀ k Z : ℝ, Mr ^ R / Real.exp (s * R) * (k * (Real.exp (s * R) * Z)) =
        Mr ^ R * k * Z := by
      intro k Z
      have := (Real.exp_pos (s * R)).ne'
      field_simp
    rw [e1, mul_assoc (R / (R - p)), e2, h5]
    ring

/-- The bound for the lower limit. -/
theorem SplitBound.lowerLimit_le (h : SplitBound q r Mq Mr Λ μ f ν g) (hq : 0 < q) (hqp : q < p)
    (hr : ENNReal.ofReal p < r) (hMq : 0 ≤ Mq) (hMr : 0 ≤ Mr) (hΛ : 0 < Λ)
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    lowerLimit p ω ν g ≤ ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p)) *
      (lowerLimit p ω μ f ^ theta q p r * weakNorm p μ f ^ (1 - theta q p r)) := by
  have hp := hq.trans hqp
  have hθ := theta_pos hq hqp hr
  have hθ' := sub_pos.2 (theta_lt_one hq hqp hr)
  have hc := splitConst_nonneg hq hqp hr hMq hMr
  set c := splitConst q p r Mq Mr
  set θ := theta q p r
  have hLN : lowerLimit p ω μ f ≤ weakNorm p μ f :=
    (lowerLimit_le_upperLimit ω).trans (upperLimit_le_weakNorm ω)
  have hL : lowerLimit p ω μ f ≠ ∞ := ne_top_of_le_ne_top hN hLN
  set N := (weakNorm p μ f).toReal with hNdef
  set L := (lowerLimit p ω μ f).toReal with hLdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have main : ∀ l : ℝ, L < l → lowerLimit p ω ν g ≤
      ENNReal.ofReal (Λ * c ^ (1 / p) * (l ^ θ * max N l ^ (1 - θ))) := by
    intro l hl
    have hl0 : 0 < l := hL0.trans_lt hl
    have hn0 : 0 < max N l := lt_max_of_lt_right hl0
    obtain ⟨α, hα, hα', hbal⟩ := balance (l := l) (n := max N l) hq hqp hr hMq hMr hl0
      (le_max_right _ _)
    have hfr : ∃ᶠ s in ω.filter, weakFun p μ f s < ENNReal.ofReal l := by
      refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
      change lowerLimit p ω μ f < _
      rwa [← ENNReal.ofReal_toReal hL, ENNReal.ofReal_lt_ofReal_iff hl0]
    refine liminf_le_of_frequently_le' ?_
    have ht : Tendsto (fun s => Λ * α⁻¹ * s) ω.filter ω.filter := ω.tendsto_mul (by positivity)
    refine ht.frequently ((hfr.and_eventually ω.eventually_pos).mono ?_)
    rintro s ⟨hs, hs0⟩
    have ht0 : 0 < α⁻¹ * s := by positivity
    have hαs : α * (α⁻¹ * s) = s := by field_simp
    have hall : ∀ t, 0 < t → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * max N l ^ p) := fun t ht =>
      tail_le_of_weakFun_le hp ht hn0.le ((weakFun_le_weakNorm ht).trans
        (by rw [← ENNReal.ofReal_toReal hN]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hrpos : r ≠ ∞ → 0 ≤ r.toReal / (r.toReal - p) := fun h =>
      div_nonneg ENNReal.toReal_nonneg (sub_pos.2 (lt_toReal hr h)).le
    have hpq := sub_pos.2 hqp
    have h1 := h.apply hMq hMr (a := s) (t := α⁻¹ * s)
      (H := (max N l / l * s) ^ q * (s ^ (-p) * l ^ p) +
        q / (p - q) * (max N l / l * s) ^ (q - p) * max N l ^ p)
      (W := if r = ∞ then 0 else r.toReal / (r.toReal - p) * s ^ (r.toReal - p) * max N l ^ p)
      hs0 ht0 (fun h' => by
        have := mul_le_mul_of_nonneg_right (hα' h') ht0.le
        rwa [mul_assoc, hαs, one_mul] at this)
      (by positivity) (by
        split_ifs with h'
        · exact le_rfl
        · have := hrpos h'; positivity)
      (lintegral_high_le hf hq hqp (by positivity) (by positivity) (by positivity)
        (tail_le_of_weakFun_le hp hs0 hl0.le hs.le)
        fun t ht => hall t (lt_trans (by positivity) ht))
      (fun h' => by
        rw [ite_eq_right h']
        exact lintegral_low_le hf hp (lt_toReal hr h') hs0 (by positivity)
          fun t ht _ => hall t ht)
    have h2 := hbal (α⁻¹ * s) ht0
    rw [hαs] at h2
    have h3 := weakFun_mul_le (ν := ν) (g := g) hp hΛ ht0 (by positivity)
      (h1.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by
        congr 1; split_ifs <;> rfl)) h2)))
    rw [mul_assoc Λ α⁻¹ s]
    refine h3.trans (le_of_eq ?_)
    rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]
  have hlim : Tendsto (fun l : ℝ => ENNReal.ofReal (Λ * c ^ (1 / p) * (l ^ θ * max N l ^ (1 - θ))))
      (𝓝[>] L) (𝓝 (ENNReal.ofReal (Λ * c ^ (1 / p) * (L ^ θ * max N L ^ (1 - θ))))) := by
    refine (ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((Real.continuous_rpow_const hθ.le).mul
        ((Real.continuous_rpow_const hθ'.le).comp
          (continuous_const.max continuous_id))))).continuousWithinAt
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono main)).trans (le_of_eq ?_)
  rw [max_eq_left (ENNReal.toReal_mono hN hLN),
    ENNReal.ofReal_mul (by positivity : 0 ≤ Λ * c ^ (1 / p)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ θ), ← ENNReal.ofReal_rpow_of_nonneg hL0 hθ.le,
    ← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := weakNorm p μ f)) hθ'.le,
    ENNReal.ofReal_toReal hL, ENNReal.ofReal_toReal hN]

/-- The classical bound for the supremum, with the same constant. -/
theorem SplitBound.weakNorm_le (h : SplitBound q r Mq Mr Λ μ f ν g) (hq : 0 < q) (hqp : q < p)
    (hr : ENNReal.ofReal p < r) (hMq : 0 ≤ Mq) (hMr : 0 ≤ Mr) (hΛ : 0 < Λ)
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) :
    weakNorm p ν g ≤ ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p)) * weakNorm p μ f := by
  have hp := hq.trans hqp
  have hc := splitConst_nonneg hq hqp hr hMq hMr
  set c := splitConst q p r Mq Mr
  set N := (weakNorm p μ f).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have main : ∀ n : ℝ, N < n → weakNorm p ν g ≤ ENNReal.ofReal (Λ * c ^ (1 / p) * n) := by
    intro n hn
    have hn0 : 0 < n := hN0.trans_lt hn
    obtain ⟨α, hα, hα', hbal⟩ := balance (l := n) (n := n) hq hqp hr hMq hMr hn0 le_rfl
    refine iSup₂_le fun u hu => ?_
    have ht0 : 0 < Λ⁻¹ * u := by positivity
    have hu' : Λ * (Λ⁻¹ * u) = u := by field_simp
    set t := Λ⁻¹ * u
    have hall : ∀ t, 0 < t → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * n ^ p) := fun t ht =>
      tail_le_of_weakFun_le hp ht hn0.le ((weakFun_le_weakNorm ht).trans
        (by rw [← ENNReal.ofReal_toReal hN]; exact ENNReal.ofReal_le_ofReal hn.le))
    have hpq := sub_pos.2 hqp
    have hαt : 0 < α * t := by positivity
    have h1 := h.apply hMq hMr (a := α * t) (t := t)
      (H := (n / n * (α * t)) ^ q * ((α * t) ^ (-p) * n ^ p) +
        q / (p - q) * (n / n * (α * t)) ^ (q - p) * n ^ p)
      (W := if r = ∞ then 0 else
        r.toReal / (r.toReal - p) * (α * t) ^ (r.toReal - p) * n ^ p)
      hαt ht0 (fun h' => by
        have := mul_le_mul_of_nonneg_right (hα' h') ht0.le
        rwa [mul_assoc, one_mul] at this)
      (by positivity) (by
        split_ifs with h'
        · exact le_rfl
        · have := div_nonneg (ENNReal.toReal_nonneg (a := r)) (sub_pos.2 (lt_toReal hr h')).le
          positivity)
      (lintegral_high_le hf hq hqp (by positivity) (by positivity) (by positivity)
        (hall _ hαt) fun t ht => hall t (lt_trans (by positivity) ht))
      (fun h' => by
        rw [ite_eq_right h']
        exact lintegral_low_le hf hp (lt_toReal hr h') hαt (by positivity) fun t ht _ => hall t ht)
    have h3 := weakFun_mul_le (ν := ν) (g := g) hp hΛ ht0 (by positivity)
      (h1.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by
        congr 1; split_ifs <;> rfl)) (hbal t ht0))))
    rw [hu'] at h3
    refine h3.trans (le_of_eq ?_)
    rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one, ← Real.rpow_add hn0, add_sub_cancel, Real.rpow_one,
      ← mul_assoc]
  have hlim : Tendsto (fun n : ℝ => ENNReal.ofReal (Λ * c ^ (1 / p) * n))
      (𝓝[>] N) (𝓝 (ENNReal.ofReal (Λ * c ^ (1 / p) * N))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousWithinAt
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono main)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN]

/-! ### The upper limit -/

omit [MeasurableSpace X] in
theorem enorm_high_le (a κ : ℝ) (f : X → E) (x : X) :
    ‖high a f x‖ₑ ≤ ‖high a (low κ f) x‖ₑ + ‖high κ f x‖ₑ := by
  simp only [enorm_high, enorm_low]
  split_ifs <;> simp_all

omit [MeasurableSpace X] in
theorem enorm_low_le (a κ : ℝ) (f : X → E) (x : X) :
    ‖low a f x‖ₑ ≤ ‖low a (high κ f) x‖ₑ + ‖low κ f x‖ₑ := by
  simp only [enorm_high, enorm_low]
  split_ifs <;> simp_all

/-- If two functions are disjointly supported, the integral of the power of the sum splits. -/
theorem lintegral_rpow_le_add {s : ℝ} (hs : 0 < s) {u v w : X → ℝ≥0∞} (hv : AEMeasurable v μ)
    (h : ∀ x, u x ≤ v x + w x) (hd : ∀ x, v x = 0 ∨ w x = 0) :
    ∫⁻ x, u x ^ s ∂μ ≤ ∫⁻ x, v x ^ s ∂μ + ∫⁻ x, w x ^ s ∂μ := by
  rw [← lintegral_add_left' (hv.pow_const s)]
  refine lintegral_mono fun x => (ENNReal.rpow_le_rpow (h x) hs.le).trans ?_
  rcases hd x with h | h <;> simp [h, ENNReal.zero_rpow_of_pos hs]

theorem upperLimit_le_of_eventually {ω : Endpoint} (hp : 0 < p) (hΛ : 0 < Λ) {c l : ℝ}
    (hc : 0 ≤ c) (hl : 0 < l) {e : ℝ → ℝ} (he : Tendsto e ω.filter (𝓝 0))
    (he0 : ∀ᶠ t in ω.filter, 0 ≤ e t)
    (h : ∀ᶠ t in ω.filter, tail ν g (Λ * t) ≤ ENNReal.ofReal (t ^ (-p) * (c * l ^ p + e t))) :
    upperLimit p ω ν g ≤ ENNReal.ofReal (Λ * c ^ (1 / p) * l) := by
  have h1 : ∀ᶠ t in ω.filter,
      weakFun p ν g (Λ * t) ≤ ENNReal.ofReal (Λ * (c * l ^ p + e t) ^ (1 / p)) := by
    filter_upwards [h, he0, ω.eventually_pos] with t ht ht0 htp using
      weakFun_mul_le hp hΛ htp (by positivity) ht
  have h2 : Tendsto (fun u => Λ⁻¹ * u) ω.filter ω.filter := ω.tendsto_mul (by positivity)
  have h3 : ∀ᶠ u in ω.filter,
      weakFun p ν g u ≤ ENNReal.ofReal (Λ * (c * l ^ p + e (Λ⁻¹ * u)) ^ (1 / p)) := by
    filter_upwards [h2.eventually h1] with u hu
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at hu
  have h4 : Tendsto (fun u => ENNReal.ofReal (Λ * (c * l ^ p + e (Λ⁻¹ * u)) ^ (1 / p))) ω.filter
      (𝓝 (ENNReal.ofReal (Λ * (c * l ^ p + 0) ^ (1 / p)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (((Real.continuous_rpow_const
      (by positivity)).tendsto _ |>.comp ((he.comp h2).const_add _)).const_mul Λ)
  refine (limsup_le_limsup h3).trans (h4.limsup_eq.trans_le (le_of_eq ?_))
  rw [add_zero, Real.mul_rpow hc (by positivity), ← Real.rpow_mul hl.le,
    mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]

/-- The bound for the upper limit, which is linear in the upper limit of `f`. -/
theorem SplitBound.upperLimit_le (h : SplitBound q r Mq Mr Λ μ f ν g) (hq : 0 < q) (hqp : q < p)
    (hr : ENNReal.ofReal p < r) (hMq : 0 ≤ Mq) (hMr : 0 ≤ Mr) (hΛ : 0 < Λ)
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    upperLimit p ω ν g ≤
      ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p)) * upperLimit p ω μ f := by
  have hp := hq.trans hqp
  have hpq := sub_pos.2 hqp
  have hc := splitConst_nonneg hq hqp hr hMq hMr
  have hL : upperLimit p ω μ f ≠ ∞ := ne_top_of_le_ne_top hN (upperLimit_le_weakNorm ω)
  set N := (weakNorm p μ f).toReal with hNdef
  set L := (upperLimit p ω μ f).toReal with hLdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hall : ∀ t, 0 < t → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * N ^ p) := fun t ht =>
    tail_le_of_weakFun_le hp ht hN0 ((weakFun_le_weakNorm ht).trans_eq
      (ENNReal.ofReal_toReal hN).symm)
  have main : ∀ l : ℝ, L < l → upperLimit p ω ν g ≤
      ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p) * l) := by
    intro l hl
    have hl0 : 0 < l := hL0.trans_lt hl
    obtain ⟨α, hα, hα', hbal⟩ := balance (l := l) (n := l) hq hqp hr hMq hMr hl0 le_rfl
    rw [← Real.rpow_add hl0, add_sub_cancel, Real.rpow_one] at hbal
    have hev : ∀ᶠ s in ω.filter, tail μ f s ≤ ENNReal.ofReal (s ^ (-p) * l ^ p) := by
      have : ∀ᶠ s in ω.filter, weakFun p μ f s < ENNReal.ofReal l := by
        refine eventually_lt_of_limsup_lt ?_ (by isBoundedDefault)
        change upperLimit p ω μ f < _
        rwa [← ENNReal.ofReal_toReal hL, ENNReal.ofReal_lt_ofReal_iff hl0]
      filter_upwards [this, ω.eventually_pos] with s hs hs0 using
        tail_le_of_weakFun_le hp hs0 hl0.le hs.le
    have hat : ∀ t, 0 < t → r = ∞ → Mr * (α * t) ≤ t := fun t ht h' => by
      have := mul_le_mul_of_nonneg_right (hα' h') ht.le
      rwa [mul_assoc, one_mul] at this
    have hw : ∀ t, 0 < t → 0 ≤ if r = ∞ then 0 else
        r.toReal / (r.toReal - p) * (α * t) ^ (r.toReal - p) * l ^ p := fun t ht => by
      split_ifs with h'
      · exact le_rfl
      · have := div_nonneg (ENNReal.toReal_nonneg (a := r)) (sub_pos.2 (lt_toReal hr h')).le
        positivity
    cases ω with
    | zero =>
      obtain ⟨κ, hκ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      replace hκ : 0 < κ := hκ
      obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∫⁻ x, ‖high κ f x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal B :=
        ⟨_, by positivity, lintegral_high_le hf hq hqp hκ (by positivity) (by positivity)
          (hall κ hκ) fun t ht => hall t (hκ.trans ht)⟩
      refine upperLimit_le_of_eventually (e := fun t => Mq ^ q * B * t ^ (p - q)) hp hΛ hc hl0
        ?_ ?_ ?_
      · have : Tendsto (fun t : ℝ => Mq ^ q * B * t ^ (p - q)) (𝓝 0)
            (𝓝 (Mq ^ q * B * 0 ^ (p - q))) :=
          ((Real.continuous_rpow_const hpq.le).tendsto 0).const_mul _
        rw [Real.zero_rpow hpq.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Endpoint.zero.eventually_pos] with t ht using by positivity
      · have hlt : ∀ᶠ t in Endpoint.zero.filter, α * t < κ := by
          have : Tendsto (fun t => α * t) Endpoint.zero.filter (𝓝 0) :=
            (Endpoint.zero.tendsto_mul hα).mono_right nhdsWithin_le_nhds
          exact this.eventually_lt_const hκ
        filter_upwards [hlt, Endpoint.zero.eventually_pos] with t htκ ht
        have hαt : 0 < α * t := by positivity
        have hs : ∀ s, 0 < s → s < κ → tail μ f s ≤ ENNReal.ofReal (s ^ (-p) * l ^ p) :=
          fun s h1 h2 => hsub ⟨h1, h2⟩
        have hhigh : ∫⁻ x, ‖high (α * t) f x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal
            ((l / l * (α * t)) ^ q * ((α * t) ^ (-p) * l ^ p) +
              q / (p - q) * (l / l * (α * t)) ^ (q - p) * l ^ p + B) := by
          rw [ENNReal.ofReal_add (by positivity) hB0]
          refine (lintegral_rpow_le_add hq (aestronglyMeasurable_high
            (aestronglyMeasurable_low hf κ) _).eNorm (enorm_high_le _ κ f) fun x => ?_).trans
            (add_le_add (lintegral_high_le (aestronglyMeasurable_low hf κ) hq hqp (by positivity)
              (by positivity) (by positivity) ((tail_low_le _ _).trans (hs _ hαt htκ))
              fun s h1 => ?_) hB)
          · simp only [enorm_high, enorm_low]
            split_ifs <;> simp_all
          · have h1' : 0 < s := lt_trans (by positivity) h1
            rcases lt_or_ge s κ with h2 | h2
            · exact (tail_low_le _ _).trans (hs s h1' h2)
            · rw [tail_low_eq_zero h2]; exact zero_le
        refine (h.apply hMq hMr hαt ht (hat t ht) (by positivity) (hw t ht) hhigh fun h' => by
          rw [ite_eq_right h']
          exact lintegral_low_le hf hp (lt_toReal hr h') hαt (by positivity)
            fun s h1 h2 => hs s h1 (h2.trans htκ)).trans (ENNReal.ofReal_le_ofReal ?_)
        have h5 := hbal t ht
        have h6 : (Mq / t) ^ q * B = t ^ (-p) * (Mq ^ q * B * t ^ (p - q)) := by
          rw [Real.div_rpow hMq ht.le, Real.rpow_sub ht, Real.rpow_neg ht.le]
          have : t ^ p ≠ 0 := by positivity
          field_simp
        rw [mul_add (t ^ (-p)), ← h6, mul_add ((Mq / t) ^ q)]
        refine le_trans (le_of_eq ?_) (add_le_add_left h5 _)
        split_ifs <;> ring
    | infty =>
      obtain ⟨κ, hκ, hs⟩ : ∃ κ : ℝ, 0 < κ ∧
          ∀ s, κ ≤ s → tail μ f s ≤ ENNReal.ofReal (s ^ (-p) * l ^ p) := by
        obtain ⟨κ, hκ⟩ := eventually_atTop.1 hev
        exact ⟨max κ 1, by positivity, fun s h => hκ s ((le_max_left _ _).trans h)⟩
      obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧
          (r ≠ ∞ → ∫⁻ x, ‖low κ f x‖ₑ ^ r.toReal ∂μ ≤ ENNReal.ofReal B) := by
        by_cases h' : r = ∞
        · exact ⟨0, le_rfl, fun h => absurd h' h⟩
        · have := div_nonneg (ENNReal.toReal_nonneg (a := r)) (sub_pos.2 (lt_toReal hr h')).le
          exact ⟨_, by positivity, fun _ => lintegral_low_le hf hp (lt_toReal hr h') hκ
            (by positivity) fun t ht _ => hall t ht⟩
      refine upperLimit_le_of_eventually
        (e := fun t => if r = ∞ then 0 else Mr ^ r.toReal * B * t ^ (p - r.toReal)) hp hΛ hc hl0
        ?_ ?_ ?_
      · split_ifs with h'
        · exact tendsto_const_nhds
        · have := (tendsto_rpow_neg_atTop (sub_pos.2 (lt_toReal hr h'))).const_mul
            (Mr ^ r.toReal * B)
          simp only [neg_sub, mul_zero] at this
          exact this
      · filter_upwards [Endpoint.infty.eventually_pos] with t ht
        split_ifs <;> positivity
      · have hlt : ∀ᶠ t in Endpoint.infty.filter, κ ≤ α * t :=
          (Endpoint.infty.tendsto_mul hα).eventually (eventually_ge_atTop κ)
        filter_upwards [hlt, Endpoint.infty.eventually_pos] with t htκ ht
        have hαt : 0 < α * t := by positivity
        have hhigh := lintegral_high_le (μ := μ) (f := f) (q := q) (p := p) (a := α * t)
          (b := l / l * (α * t)) (l := (α * t) ^ (-p) * l ^ p) (n := l ^ p) hf hq hqp
          (by positivity) (by positivity) (by positivity) (hs _ htκ) fun s h1 => hs s (by
            rw [div_self hl0.ne', one_mul] at h1
            exact htκ.trans h1.le)
        refine (h.apply hMq hMr (W := (if r = ∞ then 0 else
            r.toReal / (r.toReal - p) * (α * t) ^ (r.toReal - p) * l ^ p) + B) hαt ht (hat t ht)
          (by positivity) (add_nonneg (hw t ht) hB0) hhigh fun h' => ?_).trans
          (ENNReal.ofReal_le_ofReal ?_)
        · rw [ENNReal.ofReal_add (hw t ht) hB0, ite_eq_right h']
          refine (lintegral_rpow_le_add (hp.trans (lt_toReal hr h')) (aestronglyMeasurable_low
            (aestronglyMeasurable_high hf κ) _).eNorm (enorm_low_le _ κ f) fun x => ?_).trans
            (add_le_add (lintegral_low_le (aestronglyMeasurable_high hf κ) hp (lt_toReal hr h')
              hαt (by positivity) fun s h1 _ => ?_) (hB h'))
          · simp only [enorm_high, enorm_low]
            split_ifs <;> simp_all
          · refine ((tail_high_le κ s).trans (hs _ (le_max_left _ _))).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
            exact Real.rpow_le_rpow_of_nonpos h1 (le_max_right _ _) (by linarith)
        · have h5 := hbal t ht
          by_cases h' : r = ∞
          · simp only [h', ite_true, add_zero] at h5 ⊢
            exact h5
          · simp only [h', ite_false] at h5 ⊢
            have h6 : (Mr / t) ^ r.toReal * B =
                t ^ (-p) * (Mr ^ r.toReal * B * t ^ (p - r.toReal)) := by
              rw [Real.div_rpow hMr ht.le, Real.rpow_sub ht, Real.rpow_neg ht.le]
              have : t ^ p ≠ 0 := by positivity
              field_simp
            rw [mul_add (t ^ (-p)), ← h6, mul_add ((Mr / t) ^ r.toReal), ← add_assoc]
            exact add_le_add_left h5 _
  have hlim : Tendsto (fun n : ℝ => ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p) * n))
      (𝓝[>] L) (𝓝 (ENNReal.ofReal (Λ * splitConst q p r Mq Mr ^ (1 / p) * L))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousWithinAt
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono main)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hL]

end AsymptoticMarcinkiewicz
