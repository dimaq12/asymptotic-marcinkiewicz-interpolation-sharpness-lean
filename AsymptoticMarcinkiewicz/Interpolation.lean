import AsymptoticMarcinkiewicz.Core

/-!
# Asymptotic interpolation for quasi-sublinear operators

An operator is a map `T : (X → E) → Y → F`; the hypotheses concern only its values on `L^q(μ)`, on
`L^r(μ)` and on sums of two such functions, and no measurability of `T f` is needed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [ENorm F]

/-- The quasi-norm of weak `L^s` for `0 < s ≤ ∞`; for `s = ∞` it is the essential supremum. -/
noncomputable def weakNormE (s : ℝ≥0∞) (ν : Measure Y) (g : Y → F) : ℝ≥0∞ :=
  if s = ∞ then eLpNormEssSup g ν else weakNorm s.toReal ν g

/-- Boundedness from `L^s(μ)` to weak `L^s(ν)` with constant `M`. -/
def IsWeakType (s : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) (T : (X → E) → Y → F) (M : ℝ≥0) : Prop :=
  ∀ g, MemLp g s μ → weakNormE s ν (T g) ≤ M * eLpNorm g s μ

/-- Quasi-sublinearity with constant `K` on sums of a function in `L^q` and a function in `L^r`. -/
def IsQuasiSublinear (q r : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) (T : (X → E) → Y → F)
    (K : ℝ≥0) : Prop :=
  ∀ g h, MemLp g q μ → MemLp h r μ → ∀ᵐ y ∂ν, ‖T (g + h) y‖ₑ ≤ K * (‖T g y‖ₑ + ‖T h y‖ₑ)

/-- The constant of the interpolation theorem. -/
noncomputable def interpConst (K : ℝ≥0) (q p : ℝ) (r : ℝ≥0∞) (Mq Mr : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * K * splitConst q p r Mq Mr ^ (1 / p))

theorem interpConst_ne_top (K : ℝ≥0) (q p : ℝ) (r : ℝ≥0∞) (Mq Mr : ℝ≥0) :
    interpConst K q p r Mq Mr ≠ ∞ := ENNReal.ofReal_ne_top

variable {μ : Measure X} {ν : Measure Y}

/-- The tail of a function which is dominated by a sum. -/
theorem tail_le_add {G U V : Y → F} {K : ℝ≥0} (h : ∀ᵐ y ∂ν, ‖G y‖ₑ ≤ K * (‖U y‖ₑ + ‖V y‖ₑ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail ν G (K * (a + b)) ≤ tail ν U a + tail ν V b := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h] with y hy hG
  change ENNReal.ofReal (K * (a + b)) < ‖G y‖ₑ at hG
  change ENNReal.ofReal a < ‖U y‖ₑ ∨ ENNReal.ofReal b < ‖V y‖ₑ
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  refine absurd (hG.trans_le hy) (not_lt.2 ?_)
  rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add ha hb, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (add_le_add hcon.1 hcon.2) _

/-- A weak type bound as a bound for the tail. -/
theorem tail_le_of_weakNorm_le {s : ℝ} (hs : 0 < s) {M : ℝ≥0} {G : Y → F} {I : ℝ≥0∞}
    (h : weakNorm s ν G ≤ M * I ^ (1 / s)) {t : ℝ} (ht : 0 < t) :
    tail ν G t ≤ ENNReal.ofReal ((M / t) ^ s) * I := by
  have h1 : ENNReal.ofReal t * tail ν G t ^ (1 / s) ≤ M * I ^ (1 / s) :=
    (weakFun_le_weakNorm ht).trans h
  have h2 : tail ν G t ^ (1 / s) ≤ ENNReal.ofReal (M / t) * I ^ (1 / s) := by
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul, mul_assoc,
      ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp [ht]) (by simp), mul_comm]
    exact h1
  have h3 := ENNReal.rpow_le_rpow h2 hs.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le] at h3

theorem IsWeakType.tail_le {s : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ∞) {T : (X → E) → Y → F} {M : ℝ≥0}
    (hT : IsWeakType s μ ν T M) {g : X → E} (hg : MemLp g s μ) {t : ℝ} (ht : 0 < t) :
    tail ν (T g) t ≤ ENNReal.ofReal ((M / t) ^ s.toReal) * ∫⁻ x, ‖g x‖ₑ ^ s.toReal ∂μ := by
  have h := hT g hg
  rw [weakNormE, ite_eq_right hs',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hs hs' hg.aestronglyMeasurable] at h
  exact tail_le_of_weakNorm_le (ENNReal.toReal_pos hs hs') h ht

theorem tail_eq_zero_of_essSup_le {G : Y → F} {t : ℝ}
    (h : eLpNormEssSup G ν ≤ ENNReal.ofReal t) : tail ν G t = 0 := by
  refine measure_mono_null (t := {y | eLpNormEssSup G ν < ‖G y‖ₑ}) (fun y hy => ?_)
    meas_eLpNormEssSup_lt
  have h1 : ENNReal.ofReal t < ‖G y‖ₑ := hy
  exact h.trans_lt h1

theorem IsWeakType.tail_eq_zero {T : (X → E) → Y → F} {M : ℝ≥0}
    (hT : IsWeakType ∞ μ ν T M) {g : X → E} (hg : MemLp g ∞ μ) {a t : ℝ}
    (hga : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal a) (h : M * a ≤ t) : tail ν (T g) t = 0 := by
  have h1 := hT g hg
  rw [weakNormE, ite_eq_left rfl, eLpNorm_exponent_top hg.aestronglyMeasurable] at h1
  have h2 : eLpNormEssSup (T g) ν ≤ ENNReal.ofReal t := by
    refine h1.trans ((mul_le_mul_right (essSup_le_of_ae_le _ (ae_of_all _ hga)) _).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  exact tail_eq_zero_of_essSup_le h2

theorem enorm_low_le_ofReal {X : Type*} (a : ℝ) (f : X → E) (x : X) :
    ‖low a f x‖ₑ ≤ ENNReal.ofReal a := by
  rw [enorm_low]
  split_ifs with h
  · exact zero_le
  · exact not_lt.1 h

/-- The estimate of the tail of `T f` at the level `2 K t` by the parts of `f`. -/
theorem tail_operator_le {T : (X → E) → Y → F} {K Mq Mr : ℝ≥0} {q : ℝ} {r : ℝ≥0∞} (hq : 0 < q)
    (hr : r ≠ 0) (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr) {f : X → E}
    {a t : ℝ} (ht : 0 < t) (hat : r = ∞ → Mr * a ≤ t)
    (h1 : MemLp (high a f) (ENNReal.ofReal q) μ) (h2 : MemLp (low a f) r μ) :
    tail ν (T f) (2 * K * t) ≤ ENNReal.ofReal ((Mq / t) ^ q) * ∫⁻ x, ‖high a f x‖ₑ ^ q ∂μ +
      if r = ∞ then 0 else
        ENNReal.ofReal ((Mr / t) ^ r.toReal) * ∫⁻ x, ‖low a f x‖ₑ ^ r.toReal ∂μ := by
  have h := hT _ _ h1 h2
  rw [high_add_low] at h
  rw [show 2 * (K : ℝ) * t = K * (t + t) by ring]
  refine (tail_le_add h ht.le ht.le).trans (add_le_add ?_ ?_)
  · have := hTq.tail_le (by simpa using hq) ENNReal.ofReal_ne_top h1 ht
    rwa [ENNReal.toReal_ofReal hq.le] at this
  · split_ifs with h'
    · subst h'
      exact (hTr.tail_eq_zero h2 (enorm_low_le_ofReal a f) (hat rfl)).le
    · exact hTr.tail_le hr h' h2 ht

theorem memLp_high {f : X → E} (hf : AEStronglyMeasurable f μ) {q p a : ℝ} (hq : 0 < q)
    (hqp : q < p) (ha : 0 < a) (hN : weakNorm p μ f ≠ ∞) :
    MemLp (high a f) (ENNReal.ofReal q) μ := by
  have hall : ∀ t, 0 < t → tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * (weakNorm p μ f).toReal ^ p) :=
    fun t ht => tail_le_of_weakFun_le (hq.trans hqp) ht ENNReal.toReal_nonneg
      ((weakFun_le_weakNorm ht).trans_eq (ENNReal.ofReal_toReal hN).symm)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hq)
    ENNReal.ofReal_ne_top (aestronglyMeasurable_high hf a), ENNReal.toReal_ofReal hq.le]
  exact (lintegral_high_le hf hq hqp ha (by positivity) (by positivity) (hall a ha)
    fun t ht => hall t (ha.trans ht)).trans_lt ENNReal.ofReal_lt_top

theorem memLp_low {f : X → E} (hf : AEStronglyMeasurable f μ) {p a : ℝ} {r : ℝ≥0∞} (hp : 0 < p)
    (hr : ENNReal.ofReal p < r) (ha : 0 < a) (hN : weakNorm p μ f ≠ ∞) :
    MemLp (low a f) r μ := by
  rw [memLp_iff]
  by_cases h : r = ∞
  · subst h
    rw [eLpNorm_exponent_top (aestronglyMeasurable_low hf a)]
    exact (essSup_le_of_ae_le _ (ae_of_all _ (enorm_low_le_ofReal a f))).trans_lt
      ENNReal.ofReal_lt_top
  · have hall : ∀ t, 0 < t →
        tail μ f t ≤ ENNReal.ofReal (t ^ (-p) * (weakNorm p μ f).toReal ^ p) :=
      fun t ht => tail_le_of_weakFun_le hp ht ENNReal.toReal_nonneg
        ((weakFun_le_weakNorm ht).trans_eq (ENNReal.ofReal_toReal hN).symm)
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ne_bot_of_gt hr) h
      (aestronglyMeasurable_low hf a)]
    exact (lintegral_low_le hf hp (lt_toReal hr h) ha (by positivity)
      fun t ht _ => hall t ht).trans_lt ENNReal.ofReal_lt_top

section main
variable {T : (X → E) → Y → F} {K Mq Mr : ℝ≥0} {q p : ℝ} {r : ℝ≥0∞}

theorem splitBound_of_weakType (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) :
    SplitBound q r Mq Mr (2 * K) μ f ν (T f) := fun _ _ ha ht hat =>
  tail_operator_le hq (ne_bot_of_gt hr) hT hTq hTr ht hat (memLp_high hf hq hqp ha hN)
    (memLp_low hf (hq.trans hqp) hr ha hN)

/-- **Asymptotic interpolation, lower limits.** -/
theorem lowerLimit_interpolation (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hK : 0 < K) (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    lowerLimit p ω ν (T f) ≤ interpConst K q p r Mq Mr *
      (lowerLimit p ω μ f ^ theta q p r * weakNorm p μ f ^ (1 - theta q p r)) :=
  (splitBound_of_weakType hq hqp hr hT hTq hTr hf hN).lowerLimit_le hq hqp hr Mq.coe_nonneg
    Mr.coe_nonneg (by positivity) hf hN ω

/-- **Asymptotic interpolation, upper limits.** The bound is linear in the upper limit of `f` for
every quasi-sublinear operator. -/
theorem upperLimit_interpolation (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hK : 0 < K) (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    upperLimit p ω ν (T f) ≤ interpConst K q p r Mq Mr * upperLimit p ω μ f :=
  (splitBound_of_weakType hq hqp hr hT hTq hTr hf hN).upperLimit_le hq hqp hr Mq.coe_nonneg
    Mr.coe_nonneg (by positivity) hf hN ω

/-- The classical interpolation theorem for weak quasi-norms, with the same constant. -/
theorem weakNorm_interpolation (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hK : 0 < K) (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) :
    weakNorm p ν (T f) ≤ interpConst K q p r Mq Mr * weakNorm p μ f :=
  (splitBound_of_weakType hq hqp hr hT hTq hTr hf hN).weakNorm_le hq hqp hr Mq.coe_nonneg
    Mr.coe_nonneg (by positivity) hf hN

end main

/-- Elimination of the exponent: a bound with a power `θ` of a small quantity `b`, combined with
two linear comparisons which close a circle, gives a linear bound by `b`. -/
theorem le_of_le_rpow_mul {A a b B c₁ c₂ c₃ : ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hA : A ≠ ∞) (h₁ : A ≤ c₁ * a) (h₂ : a ≤ c₂ * (b ^ θ * B ^ (1 - θ))) (h₃ : B ≤ c₃ * A) :
    A ≤ (c₁ * c₂ * c₃ ^ (1 - θ)) ^ (1 / θ) * b := by
  rcases eq_or_ne A 0 with rfl | hA0
  · exact zero_le
  have h1θ : 0 < 1 - θ := by linarith
  have h : A ^ θ * A ^ (1 - θ) ≤ (c₁ * c₂ * c₃ ^ (1 - θ) * b ^ θ) * A ^ (1 - θ) := by
    rw [← ENNReal.rpow_add _ _ hA0 hA, add_sub_cancel, ENNReal.rpow_one]
    calc A ≤ c₁ * (c₂ * (b ^ θ * (c₃ * A) ^ (1 - θ))) :=
          h₁.trans (mul_le_mul_right (h₂.trans (by gcongr)) _)
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le]; ring
  have h' := (ENNReal.mul_le_mul_iff_left (by simp [hA0, hA]) (by simp [hA0, hA])).1 h
  have h'' := ENNReal.rpow_le_rpow h' (by positivity : 0 ≤ 1 / θ)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hθ.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h''

end AsymptoticMarcinkiewicz
