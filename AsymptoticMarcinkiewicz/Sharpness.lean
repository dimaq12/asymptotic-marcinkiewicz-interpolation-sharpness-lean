import AsymptoticMarcinkiewicz.Model

/-!
# Optimality of the exponent

Step functions with widely spaced values are inserted into the model operator, on the half-line for
both ends, and on the positive integers with the counting measure for the end `t → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The values of `f` are powers of `b`, and for `m ∈ S` the value `b ^ m` is attained or exceeded on
a set of measure `(b ^ m) ^ (-p)`. The second condition records the tail between two values. -/
structure IsLacunary (p b : ℝ) (S : Set ℤ) (μ : Measure X) (f : X → E) : Prop where
  level : ∀ m ∈ S, μ {x | ENNReal.ofReal (b ^ m) ≤ ‖f x‖ₑ} = ENNReal.ofReal ((b ^ m) ^ (-p))
  tail_eq : ∀ m ∈ S, ∀ t, b ^ (m - 1) ≤ t → t < b ^ m →
    tail μ f t = ENNReal.ofReal ((b ^ m) ^ (-p))

section lacunary
variable {p b : ℝ} {S : Set ℤ} {μ : Measure X} {f : X → E}

theorem exists_between_powers (hb : 1 < b) {t : ℝ} (ht : 0 < t) :
    ∃ m : ℤ, b ^ (m - 1) ≤ t ∧ t < b ^ m := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow ht hb
  exact ⟨n + 1, by simpa using h1, h2⟩

theorem IsLacunary.weakFun_eq (h : IsLacunary p b S μ f) (hp : 0 < p) (hb : 1 < b) {m : ℤ}
    (hm : m ∈ S) {t : ℝ} (h1 : b ^ (m - 1) ≤ t) (h2 : t < b ^ m) :
    weakFun p μ f t = ENNReal.ofReal (t / b ^ m) := by
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < b ^ m := by positivity
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
  rw [weakFun, h.tail_eq m hm t h1 h2, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by positivity), ← Real.rpow_mul hm0.le, show -p * (1 / p) = -1 by field_simp,
    Real.rpow_neg_one, ← ENNReal.ofReal_mul ht.le, div_eq_mul_inv]

theorem IsLacunary.weakFun_le_one (h : IsLacunary p b S μ f) (hp : 0 < p) (hb : 1 < b) {m : ℤ}
    (hm : m ∈ S) {t : ℝ} (h1 : b ^ (m - 1) ≤ t) (h2 : t < b ^ m) : weakFun p μ f t ≤ 1 := by
  have hb0 : 0 < b := by linarith
  rw [h.weakFun_eq hp hb hm h1 h2, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).2 h2.le)

theorem IsLacunary.inv_le_weakFun (h : IsLacunary p b S μ f) (hp : 0 < p) (hb : 1 < b) {m : ℤ}
    (hm : m ∈ S) {t : ℝ} (h1 : b ^ (m - 1) ≤ t) (h2 : t < b ^ m) :
    ENNReal.ofReal b⁻¹ ≤ weakFun p μ f t := by
  have hb0 : 0 < b := by linarith
  rw [h.weakFun_eq hp hb hm h1 h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  rw [zpow_sub_one₀ hb0.ne', mul_comm]

theorem IsLacunary.one_le_weakNorm (h : IsLacunary p b S μ f) (hp : 0 < p) (hb : 1 < b) {m : ℤ}
    (hm : m ∈ S) : 1 ≤ weakNorm p μ f := by
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < b ^ m := by positivity
  have hlim : Tendsto (fun t => ENNReal.ofReal (t / b ^ m)) (𝓝[<] (b ^ m)) (𝓝 1) := by
    have : Tendsto (fun t => ENNReal.ofReal (t / b ^ m)) (𝓝 (b ^ m))
        (𝓝 (ENNReal.ofReal (b ^ m / b ^ m))) :=
      (ENNReal.continuous_ofReal.comp (continuous_id.div_const _)).tendsto _
    rw [div_self hm0.ne', ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have hlt : b ^ (m - 1) < b ^ m := zpow_lt_zpow_right₀ hb (by simp)
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  rw [← h.weakFun_eq hp hb hm ht.1.le ht.2]
  exact weakFun_le_weakNorm (lt_trans (zpow_pos hb0 _) ht.1)

theorem IsLacunary.lowerLimit_eq (h : IsLacunary p b S μ f) (hp : 0 < p) (hb : 1 < b)
    {ω : Endpoint}
    (hS : ∀ᶠ t in ω.filter, ∀ m : ℤ, b ^ (m - 1) ≤ t → t < b ^ m → m ∈ S) :
    lowerLimit p ω μ f = ENNReal.ofReal b⁻¹ := by
  have hb0 : 0 < b := by linarith
  refine le_antisymm (liminf_le_of_frequently_le' ?_) (le_liminf_of_le (by isBoundedDefault) ?_)
  · have hfr : ∃ᶠ t in ω.filter, ∃ m : ℤ, t = b ^ (m - 1) := by
      cases ω with
      | zero =>
        have : Tendsto (fun n : ℕ => b⁻¹ ^ n) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hb), Eventually.of_forall fun n => ?_⟩
          exact pow_pos (inv_pos.2 hb0) n
        exact this.frequently (Eventually.of_forall fun n => ⟨1 - n, by simp⟩).frequently
      | infty =>
        exact (tendsto_pow_atTop_atTop_of_one_lt hb).frequently
          (Eventually.of_forall fun n : ℕ => ⟨1 + n, by simp⟩).frequently
    refine (hfr.and_eventually hS).mono ?_
    rintro t ⟨⟨m, rfl⟩, ht⟩
    have hlt : b ^ (m - 1) < b ^ m := zpow_lt_zpow_right₀ hb (by simp)
    rw [h.weakFun_eq hp hb (ht m le_rfl hlt) le_rfl hlt, zpow_sub_one₀ hb0.ne',
      mul_div_cancel_left₀ _ (zpow_pos hb0 m).ne']
  · filter_upwards [hS, ω.eventually_pos] with t ht ht0
    obtain ⟨m, h1, h2⟩ := exists_between_powers hb ht0
    exact h.inv_le_weakFun hp hb (ht m h1 h2) h1 h2

theorem IsLacunary.le_lowerLimit_model [NormedSpace ℝ E] {q : ℝ} {r : ℝ≥0∞}
    (h : IsLacunary p b S μ f) (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) (hb : 1 < b)
    (hf : AEStronglyMeasurable f μ) {ω : Endpoint}
    (hS : ∀ᶠ t in ω.filter, ∀ m : ℤ, b ^ (m - 1) ≤ t → t < b ^ m → m ∈ S ∧ m - 1 ∈ S) :
    ENNReal.ofReal (b ^ (-theta q p r)) ≤
      lowerLimit p ω (μ.prod halfLine) (model X E q r f) := by
  have hb0 : 0 < b := by linarith
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hS, ω.eventually_pos] with t ht ht0
  obtain ⟨m, h1, h2⟩ := exists_between_powers hb ht0
  obtain ⟨hm, hm'⟩ := ht m h1 h2
  have e : b ^ m / b = b ^ (m - 1) := by rw [zpow_sub_one₀ hb0.ne', div_eq_mul_inv]
  refine le_weakFun_model hq hqp hr hf (a := b ^ m) (by positivity) hb (e ▸ h1) h2
    (h.level m hm).ge ?_
  rw [e]
  exact (h.level _ hm').ge

end lacunary

/-! ### The step function on the half-line -/

/-- The function on `(0, ∞)` with the value `b ^ m` for `b ^ (-(m + 1) p) < x ≤ b ^ (-m p)`. -/
noncomputable def step (p b x : ℝ) : ℝ := b ^ (-⌈Real.logb (b ^ p) x⌉)

theorem measurable_step (p b : ℝ) : Measurable (step p b) := by
  have h : Measurable fun x : ℝ => ⌈Real.logb (b ^ p) x⌉ :=
    Int.measurable_ceil.comp (Real.measurable_log.div_const _)
  exact (measurable_from_top (f := fun m : ℤ => b ^ (-m))).comp h

theorem lt_iff_le_of_zpow {b : ℝ} (hb : 1 < b) {m : ℤ} {t : ℝ} (h1 : b ^ (m - 1) ≤ t)
    (h2 : t < b ^ m) (j : ℤ) : t < b ^ j ↔ b ^ m ≤ b ^ j := by
  constructor
  · intro h
    have : m - 1 < j := (zpow_lt_zpow_iff_right₀ hb).1 (h1.trans_lt h)
    exact zpow_le_zpow_right₀ hb.le (by omega)
  · exact fun h => h2.trans_le h

theorem isLacunary_step {p b : ℝ} (hp : 0 < p) (hb : 1 < b) :
    IsLacunary p b univ halfLine (step p b) := by
  have hb0 : 0 < b := by linarith
  have hbp : 1 < b ^ p := Real.one_lt_rpow hb hp
  have hen : ∀ x, ‖step p b x‖ₑ = ENNReal.ofReal (step p b x) := fun x =>
    Real.eNorm_of_nonneg (by unfold step; positivity)
  have hlev : ∀ m : ℤ, halfLine {x | ENNReal.ofReal (b ^ m) ≤ ‖step p b x‖ₑ} =
      ENNReal.ofReal ((b ^ m) ^ (-p)) := by
    intro m
    rw [halfLine, Measure.restrict_apply' measurableSet_Ioi,
      show {x | ENNReal.ofReal (b ^ m) ≤ ‖step p b x‖ₑ} ∩ Ioi 0 = Ioc 0 ((b ^ m) ^ (-p)) from ?_,
      Real.volume_Ioc, sub_zero]
    ext x
    have hx : 0 < x → (ENNReal.ofReal (b ^ m) ≤ ‖step p b x‖ₑ ↔ x ≤ (b ^ m) ^ (-p)) := by
      intro hx
      rw [hen, ENNReal.ofReal_le_ofReal_iff (by unfold step; positivity), step,
        zpow_le_zpow_iff_right₀ hb, le_neg, Int.ceil_le, Real.logb_le_iff_le_rpow hbp hx,
        ← Real.rpow_mul hb0.le, ← Real.rpow_intCast, ← Real.rpow_mul hb0.le]
      push_cast
      rw [mul_neg, mul_neg, mul_comm p]
    exact ⟨fun h => ⟨h.2, (hx h.2).1 h.1⟩, fun h => ⟨(hx h.1).2 h.2, h.1⟩⟩
  refine ⟨fun m _ => hlev m, fun m _ t h1 h2 => ?_⟩
  rw [← hlev m, tail]
  congr 1
  ext x
  change ENNReal.ofReal t < ‖step p b x‖ₑ ↔ ENNReal.ofReal (b ^ m) ≤ ‖step p b x‖ₑ
  rw [hen, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans (by positivity) h1),
    ENNReal.ofReal_le_ofReal_iff (by unfold step; positivity)]
  exact lt_iff_le_of_zpow hb h1 h2 _

theorem weakNorm_step {p b : ℝ} (hp : 0 < p) (hb : 1 < b) : weakNorm p halfLine (step p b) = 1 := by
  refine le_antisymm (iSup₂_le fun t ht => ?_)
    ((isLacunary_step hp hb).one_le_weakNorm hp hb (mem_univ 0))
  obtain ⟨m, h1, h2⟩ := exists_between_powers hb ht
  exact (isLacunary_step hp hb).weakFun_le_one hp hb (mem_univ m) h1 h2

theorem lowerLimit_step {p b : ℝ} (hp : 0 < p) (hb : 1 < b) (ω : Endpoint) :
    lowerLimit p ω halfLine (step p b) = ENNReal.ofReal b⁻¹ :=
  (isLacunary_step hp hb).lowerLimit_eq hp hb (Eventually.of_forall fun _ _ _ _ => mem_univ _)

/-- For the step functions the bound for the lower limit is reversed, with constant one. -/
theorem le_lowerLimit_model_step {q p b : ℝ} {r : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    (hr : ENNReal.ofReal p < r) (hb : 1 < b) (ω : Endpoint) :
    lowerLimit p ω halfLine (step p b) ^ theta q p r *
        weakNorm p halfLine (step p b) ^ (1 - theta q p r) ≤
      lowerLimit p ω (halfLine.prod halfLine) (model ℝ ℝ q r (step p b)) := by
  have hp := hq.trans hqp
  have hb0 : 0 < b := by linarith
  rw [lowerLimit_step hp hb, weakNorm_step hp hb, ENNReal.one_rpow, mul_one,
    ENNReal.ofReal_rpow_of_pos (by positivity), Real.inv_rpow hb0.le, ← Real.rpow_neg hb0.le]
  exact (isLacunary_step hp hb).le_lowerLimit_model hq hqp hr hb
    (measurable_step p b).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ _ => ⟨mem_univ _, mem_univ _⟩)

theorem exists_base {ε C : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b, b₀ ≤ b → C * b ^ (-(s + ε)) < b ^ (-s) := by
  have h := (tendsto_rpow_atTop hε).eventually (eventually_gt_atTop C)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 h
  refine ⟨max b₀ 2, lt_max_of_lt_right one_lt_two, fun b hb => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h1 : C < b ^ ε := hb₀ b ((le_max_left _ _).trans hb)
  rw [show -s = ε + -(s + ε) by ring, Real.rpow_add hb0]
  exact mul_lt_mul_of_pos_right h1 (by positivity)

/-- **Optimality of the exponent.** For all `0 < q < r ≤ ∞` there is one linear operator, of weak
types `(q, q)` and `(r, r)` with constants one, such that for every `p` between `q` and `r`, at both
ends, the bound for the lower limit fails for every exponent larger than `θ` and every constant. -/
theorem theta_optimal {q : ℝ} {r : ℝ≥0∞} (hq : 0 < q) (hr : ENNReal.ofReal q < r) :
    ∃ T : (ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ),
      IsWeakType (ENNReal.ofReal q) halfLine (halfLine.prod halfLine) T 1 ∧
      IsWeakType r halfLine (halfLine.prod halfLine) T 1 ∧
      ∀ p : ℝ, q < p → ENNReal.ofReal p < r → ∀ ω : Endpoint, ∀ θ' : ℝ, theta q p r < θ' →
        ∀ C : ℝ≥0, ∃ f : ℝ → ℝ, Measurable f ∧ weakNorm p halfLine f = 1 ∧
          C * (lowerLimit p ω halfLine f ^ θ' * weakNorm p halfLine f ^ (1 - θ')) <
            lowerLimit p ω (halfLine.prod halfLine) (T f) := by
  refine ⟨model ℝ ℝ q r, model_weakType_left hq hr, model_weakType_right hq hr, ?_⟩
  intro p hqp hpr ω θ' hθ C
  have hp := hq.trans hqp
  obtain ⟨b, hb, h⟩ := exists_base (C := C) (sub_pos.2 hθ) (theta q p r)
  have hb0 : 0 < b := by linarith
  refine ⟨step p b, measurable_step p b, weakNorm_step hp hb, ?_⟩
  refine lt_of_lt_of_le ?_ (le_lowerLimit_model_step hq hqp hpr hb ω)
  rw [lowerLimit_step hp hb, weakNorm_step hp hb, ENNReal.one_rpow, mul_one, ENNReal.one_rpow,
    mul_one, ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.inv_rpow hb0.le, Real.inv_rpow hb0.le, ← Real.rpow_neg hb0.le, ← Real.rpow_neg hb0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have := h b le_rfl
  rwa [add_sub_cancel] at this

/-! ### The step sequence -/

/-- The sequence with the value `B ^ (-k / p)` for `B ^ (k - 1) < n + 1 ≤ B ^ k`. -/
noncomputable def stepSeq (p : ℝ) (B n : ℕ) : ℝ := ((B : ℝ) ^ (1 / p)) ^ (-(Nat.clog B (n + 1) : ℤ))

theorem isLacunary_stepSeq {p : ℝ} (hp : 0 < p) {B : ℕ} (hB : 1 < B) :
    IsLacunary p ((B : ℝ) ^ (1 / p)) (Iic 0) Measure.count (stepSeq p B) := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  set b : ℝ := (B : ℝ) ^ (1 / p) with hbdef
  have hb : 1 < b := Real.one_lt_rpow hB' (by positivity)
  have hb0 : 0 < b := by linarith
  have hen : ∀ x, ‖stepSeq p B x‖ₑ = ENNReal.ofReal (stepSeq p B x) := fun x =>
    Real.eNorm_of_nonneg (by unfold stepSeq; positivity)
  have hlev : ∀ m ∈ Iic (0 : ℤ), Measure.count {x | ENNReal.ofReal (b ^ m) ≤ ‖stepSeq p B x‖ₑ} =
      ENNReal.ofReal ((b ^ m) ^ (-p)) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by have : m ≤ 0 := hm; omega⟩
    have hset : {x | ENNReal.ofReal (b ^ (-(k : ℤ))) ≤ ‖stepSeq p B x‖ₑ} =
        (Finset.range (B ^ k) : Set ℕ) := by
      ext n
      change ENNReal.ofReal (b ^ (-(k : ℤ))) ≤ ‖stepSeq p B n‖ₑ ↔ _
      rw [hen, ENNReal.ofReal_le_ofReal_iff (by unfold stepSeq; positivity), stepSeq,
        zpow_le_zpow_iff_right₀ hb, neg_le_neg_iff, Nat.cast_le, Nat.clog_le_iff_le_pow hB,
        Finset.coe_range, mem_Iio, Nat.succ_le_iff]
    rw [hset, Measure.count_apply_finset, Finset.card_range, ← Real.rpow_intCast,
      ← Real.rpow_mul hb0.le, hbdef, ← Real.rpow_mul hB0.le,
      show 1 / p * (((-(k : ℤ) : ℤ) : ℝ) * -p) = (k : ℝ) by push_cast; field_simp,
      Real.rpow_natCast, ← Nat.cast_pow, ENNReal.ofReal_natCast]
  refine ⟨hlev, fun m hm t h1 h2 => ?_⟩
  rw [← hlev m hm, tail]
  congr 1
  ext x
  change ENNReal.ofReal t < ‖stepSeq p B x‖ₑ ↔ ENNReal.ofReal (b ^ m) ≤ ‖stepSeq p B x‖ₑ
  rw [hen, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans (by positivity) h1),
    ENNReal.ofReal_le_ofReal_iff (by unfold stepSeq; positivity)]
  exact lt_iff_le_of_zpow hb h1 h2 _

theorem weakNorm_stepSeq {p : ℝ} (hp : 0 < p) {B : ℕ} (hB : 1 < B) :
    weakNorm p Measure.count (stepSeq p B) = 1 := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hb : 1 < (B : ℝ) ^ (1 / p) := Real.one_lt_rpow hB' (by positivity)
  have hL := isLacunary_stepSeq hp hB
  refine le_antisymm (iSup₂_le fun t ht => ?_) (hL.one_le_weakNorm hp hb (m := 0) (by simp))
  obtain ⟨m, h1, h2⟩ := exists_between_powers hb ht
  by_cases hm : m ≤ 0
  · exact hL.weakFun_le_one hp hb hm h1 h2
  · have ht1 : 1 ≤ t := (one_le_zpow₀ hb.le (by omega)).trans h1
    have : tail Measure.count (stepSeq p B) t = 0 := by
      rw [tail, show {x | ENNReal.ofReal t < ‖stepSeq p B x‖ₑ} = ∅ from ?_, measure_empty]
      refine eq_empty_of_forall_notMem fun n hn => ?_
      replace hn : ENNReal.ofReal t < ‖stepSeq p B n‖ₑ := hn
      rw [Real.eNorm_of_nonneg (by unfold stepSeq; positivity),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hn
      exact absurd (ht1.trans_lt hn) (not_lt.2 (zpow_le_one_of_nonpos₀ hb.le (by simp)))
    rw [weakFun, this, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact zero_le

/-- The exponent is also optimal, for `t → 0`, if the operators act on sequences. -/
theorem theta_optimal_sequence {q : ℝ} {r : ℝ≥0∞} (hq : 0 < q) (hr : ENNReal.ofReal q < r) :
    ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ × ℝ → ℝ),
      IsWeakType (ENNReal.ofReal q) Measure.count (Measure.count.prod halfLine) T 1 ∧
      IsWeakType r Measure.count (Measure.count.prod halfLine) T 1 ∧
      ∀ p : ℝ, q < p → ENNReal.ofReal p < r → ∀ θ' : ℝ, theta q p r < θ' →
        ∀ C : ℝ≥0, ∃ f : ℕ → ℝ, Antitone f ∧ weakNorm p Measure.count f = 1 ∧
          C * (lowerLimit p .zero Measure.count f ^ θ' * weakNorm p Measure.count f ^ (1 - θ')) <
            lowerLimit p .zero (Measure.count.prod halfLine) (T f) := by
  refine ⟨model ℕ ℝ q r, model_weakType_left hq hr, model_weakType_right hq hr, ?_⟩
  intro p hqp hpr θ' hθ C
  have hp := hq.trans hqp
  obtain ⟨b₀, hb₀, h⟩ := exists_base (C := C) (sub_pos.2 hθ) (theta q p r)
  obtain ⟨B, hB2, hBb⟩ : ∃ B : ℕ, 1 < B ∧ b₀ ≤ (B : ℝ) ^ (1 / p) := by
    have h1 := ((tendsto_rpow_atTop (by positivity : 0 < 1 / p)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b₀)
    obtain ⟨B, h2, h3⟩ := (h1.and (eventually_gt_atTop 1)).exists
    exact ⟨B, h3, h2⟩
  set b : ℝ := (B : ℝ) ^ (1 / p) with hbdef
  have hb : 1 < b := hb₀.trans_le hBb
  have hb0 : 0 < b := by linarith
  have hL := isLacunary_stepSeq hp hB2
  have hS : ∀ᶠ t in Endpoint.zero.filter, ∀ m : ℤ, b ^ (m - 1) ≤ t → t < b ^ m →
      m ∈ Iic (0 : ℤ) ∧ m - 1 ∈ Iic (0 : ℤ) := by
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht m h1 _
    have : m - 1 < 0 := (zpow_lt_one_iff_right₀ hb).1 (h1.trans_lt ht.2)
    simp only [mem_Iic]
    omega
  refine ⟨stepSeq p B, fun n n' hn => zpow_le_zpow_right₀ hb.le ?_, weakNorm_stepSeq hp hB2, ?_⟩
  · exact neg_le_neg (by exact_mod_cast Nat.clog_mono_right B (by omega))
  refine lt_of_lt_of_le ?_ (hL.le_lowerLimit_model hq hqp hpr hb
    measurable_from_top.aestronglyMeasurable hS)
  rw [hL.lowerLimit_eq hp hb (hS.mono fun t ht m h1 h2 => (ht m h1 h2).1), weakNorm_stepSeq hp hB2,
    ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.inv_rpow hb0.le, ← Real.rpow_neg hb0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have := h b hBb
  rwa [add_sub_cancel] at this

end AsymptoticMarcinkiewicz
