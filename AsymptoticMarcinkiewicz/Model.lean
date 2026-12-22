import AsymptoticMarcinkiewicz.Interpolation

/-!
# The extremal linear operator

For `0 < q < r ≤ ∞` the operator `f ↦ f(x) min(y^(-1/q), y^(-1/r))`, with values in the functions on
`X × (0,∞)`, is linear and of weak type `(q,q)` and `(r,r)` with constants one. Up to the factor
`2 K` in the level its tail dominates the tail of every normalised operator, and it shows that the
exponent in the bound for the lower limit cannot be increased, for any choice of the parameters.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

/-- Lebesgue measure on the half-line `(0, ∞)`. -/
noncomputable def halfLine : Measure ℝ := volume.restrict (Ioi 0)

instance sigmaFinite_halfLine : SigmaFinite halfLine :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

/-- The function `min(y^(-1/q), y^(-1/r))`, with `y^(-1/r) = 1` for `r = ∞`. -/
noncomputable def profile (q : ℝ) (r : ℝ≥0∞) (y : ℝ) : ℝ :=
  min (y ^ (-(1 / q))) (if r = ∞ then 1 else y ^ (-(1 / r.toReal)))

/-- The measure of the set where the profile exceeds `n⁻¹`; see `halfLine_profile`. -/
noncomputable def gauge (q : ℝ) (r : ℝ≥0∞) (n : ℝ) : ℝ :=
  if 1 < n then n ^ q else if r = ∞ then 0 else n ^ r.toReal

section profile
variable {q : ℝ} {r : ℝ≥0∞}

theorem lt_rpow_neg_iff {s y a : ℝ} (hs : 0 < s) (hy : 0 < y) (ha : 0 < a) :
    s⁻¹ < y ^ (-(1 / a)) ↔ y < s ^ a := by
  have h : s⁻¹ = (s ^ a) ^ (-(1 / a)) := by
    rw [← Real.rpow_mul hs.le, show a * -(1 / a) = -1 by field_simp, Real.rpow_neg_one]
  rw [h, Real.rpow_lt_rpow_iff_of_neg (by positivity) hy (by simp [ha])]

theorem lt_profile_iff (hq : 0 < q) (hr : ENNReal.ofReal q < r) {n y : ℝ} (hn : 0 < n)
    (hy : 0 < y) : n⁻¹ < profile q r y ↔ y < gauge q r n := by
  rw [profile, lt_min_iff, lt_rpow_neg_iff hn hy hq, gauge]
  by_cases h : r = ∞
  · simp only [h, ite_true, inv_lt_one₀ hn]
    split_ifs with h1
    · simp [h1]
    · simp [h1, hy.le]
  · have hqr := lt_toReal hr h
    simp only [h, ite_false]
    rw [lt_rpow_neg_iff hn hy (hq.trans hqr)]
    split_ifs with h1
    · exact ⟨fun h => h.1, fun h => ⟨h, h.trans (Real.rpow_lt_rpow_of_exponent_lt h1 hqr)⟩⟩
    · exact ⟨fun h => h.2, fun h => ⟨h.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hn (not_lt.1 h1) hqr.le), h⟩⟩

theorem halfLine_profile (hq : 0 < q) (hr : ENNReal.ofReal q < r) {n : ℝ} (hn : 0 < n) :
    halfLine {y | n⁻¹ < profile q r y} = ENNReal.ofReal (gauge q r n) := by
  rw [halfLine, Measure.restrict_apply' measurableSet_Ioi,
    show {y | n⁻¹ < profile q r y} ∩ Ioi 0 = Ioo 0 (gauge q r n) from ?_, Real.volume_Ioo, sub_zero]
  ext y
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (lt_profile_iff hq hr hn h2).1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(lt_profile_iff hq hr hn h1).2 h2, h1⟩

theorem profile_pos {y : ℝ} (hy : 0 < y) : 0 < profile q r y :=
  lt_min (by positivity) (by split_ifs <;> positivity)

theorem measurable_profile : Measurable (profile q r) := by
  unfold profile
  split_ifs <;> fun_prop

theorem gauge_nonneg {n : ℝ} (hn : 0 ≤ n) : 0 ≤ gauge q r n := by
  unfold gauge; split_ifs <;> positivity

theorem gauge_mono (hq : 0 < q) {m n : ℝ} (hm : 0 ≤ m) (h : m ≤ n) :
    gauge q r m ≤ gauge q r n := by
  unfold gauge
  by_cases h1 : 1 < m
  · rw [ite_eq_left h1, ite_eq_left (h1.trans_le h)]
    exact Real.rpow_le_rpow hm h hq.le
  · by_cases h2 : 1 < n
    · rw [ite_eq_right h1, ite_eq_left h2]
      refine le_trans ?_ (Real.one_le_rpow h2.le hq.le)
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_le_one hm (not_lt.1 h1) ENNReal.toReal_nonneg
    · rw [ite_eq_right h1, ite_eq_right h2]
      split_ifs
      · exact le_rfl
      · exact Real.rpow_le_rpow hm h ENNReal.toReal_nonneg

theorem gauge_le_rpow_left (hr : ENNReal.ofReal q < r) (hq : 0 < q) {n : ℝ} (hn : 0 ≤ n) :
    gauge q r n ≤ n ^ q := by
  unfold gauge
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · rcases hn.eq_or_lt with rfl | hn
    · rw [Real.zero_rpow hq.ne', Real.zero_rpow (hq.trans (lt_toReal hr h2)).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hn (not_lt.1 h1) (lt_toReal hr h2).le

theorem gauge_le_rpow_right (hr : ENNReal.ofReal q < r) (h : r ≠ ∞) {n : ℝ} :
    gauge q r n ≤ n ^ r.toReal := by
  unfold gauge
  rw [ite_eq_right h]
  split_ifs with h1
  · exact Real.rpow_le_rpow_of_exponent_le h1.le (lt_toReal hr h).le
  · exact le_rfl

end profile

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The operator `f ↦ f(x) min(y^(-1/q), y^(-1/r))`. -/
noncomputable def model (X E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ)
    (r : ℝ≥0∞) : (X → E) →ₗ[ℝ] (X × ℝ → E) where
  toFun f z := profile q r z.2 • f z.1
  map_add' f g := by ext z; simp
  map_smul' c f := by ext z; simp [smul_comm c]

section model
variable {μ : Measure X} {q : ℝ} {r : ℝ≥0∞} {f : X → E}

theorem halfLine_section (hq : 0 < q) (hr : ENNReal.ofReal q < r) {t : ℝ} (ht : 0 < t) (e : E) :
    halfLine {y | ENNReal.ofReal t < ‖profile q r y • e‖ₑ} =
      ENNReal.ofReal (gauge q r (‖e‖ / t)) := by
  rcases eq_or_ne e 0 with rfl | he
  · have h1 : gauge q r (‖(0 : E)‖ / t) = 0 := by
      refine le_antisymm ((gauge_le_rpow_left hr hq (by positivity)).trans ?_)
        (gauge_nonneg (by positivity))
      simp [Real.zero_rpow hq.ne']
    rw [h1]
    simp
  · have hn : 0 < ‖e‖ := norm_pos_iff.2 he
    rw [← halfLine_profile hq hr (div_pos hn ht), halfLine,
      Measure.restrict_apply' measurableSet_Ioi, Measure.restrict_apply' measurableSet_Ioi]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, and_congr_left_iff]
    intro hy
    rw [eNorm_smul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, Real.norm_of_nonneg (profile_pos hy).le,
      inv_div, div_lt_iff₀ hn]

/-- The tail of the model operator. -/
theorem tail_model (hq : 0 < q) (hr : ENNReal.ofReal q < r) (hf : AEStronglyMeasurable f μ)
    {t : ℝ} (ht : 0 < t) :
    tail (μ.prod halfLine) (model X E q r f) t =
      ∫⁻ x, ENNReal.ofReal (gauge q r (‖f x‖ / t)) ∂μ := by
  have h1 : tail (μ.prod halfLine) (model X E q r f) t =
      tail (μ.prod halfLine) (model X E q r (hf.mk f)) t := by
    refine measure_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (μb := μ) hf.ae_eq_mk] with z hz
    have : model X E q r f z = model X E q r (hf.mk f) z := by
      change profile q r z.2 • f z.1 = profile q r z.2 • hf.mk f z.1
      rw [hz]
    change ENNReal.ofReal t < ‖model X E q r f z‖ₑ ↔
      ENNReal.ofReal t < ‖model X E q r (hf.mk f) z‖ₑ
    rw [this]
  have hm : MeasurableSet
      {z : X × ℝ | ENNReal.ofReal t < ‖model X E q r (hf.mk f) z‖ₑ} := by
    refine measurableSet_lt measurable_const ?_
    change Measurable fun z : X × ℝ => ‖profile q r z.2 • hf.mk f z.1‖ₑ
    simp only [eNorm_smul]
    exact ((measurable_profile.comp measurable_snd).eNorm).mul
      (hf.stronglyMeasurable_mk.eNorm.comp measurable_fst)
  rw [h1, tail, Measure.prod_apply hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  rw [hx]
  exact halfLine_section hq hr ht (hf.mk f x)

theorem weakNorm_model_le {s : ℝ} (hs : 0 < s) (hq : 0 < q) (hr : ENNReal.ofReal q < r)
    (hf : AEStronglyMeasurable f μ) (h : ∀ n : ℝ, 0 ≤ n → gauge q r n ≤ n ^ s) :
    weakNorm s (μ.prod halfLine) (model X E q r f) ≤ (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) ^ (1 / s) := by
  refine iSup₂_le fun t ht => ?_
  have h1 : tail (μ.prod halfLine) (model X E q r f) t ≤
      ENNReal.ofReal t⁻¹ ^ s * ∫⁻ x, ‖f x‖ₑ ^ s ∂μ := by
    rw [tail_model hq hr hf ht, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (h _ (by positivity))).trans
      (le_of_eq ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
      div_eq_inv_mul]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / s)) _).trans
    (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hs.ne', ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul ht.le,
    mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]

/-- The model operator is of weak type `(q, q)` with constant one. -/
theorem model_weakType_left (hq : 0 < q) (hr : ENNReal.ofReal q < r) :
    IsWeakType (ENNReal.ofReal q) μ (μ.prod halfLine) (model X E q r) 1 := by
  intro f hf
  rw [weakNormE, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ENNReal.coe_one, one_mul]
  exact weakNorm_model_le hq hq hr hf.aestronglyMeasurable fun n hn => gauge_le_rpow_left hr hq hn

/-- The model operator is of weak type `(r, r)` with constant one. -/
theorem model_weakType_right (hq : 0 < q) (hr : ENNReal.ofReal q < r) :
    IsWeakType r μ (μ.prod halfLine) (model X E q r) 1 := by
  intro f hf
  rw [ENNReal.coe_one, one_mul]
  by_cases h : r = ∞
  · subst h
    rw [weakNormE, ite_eq_left rfl, eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ ?_
    have h0 : ∀ᵐ y ∂halfLine, 0 < y := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := halfLine)).ae
      (eNorm_ae_le_eLpNormEssSup f μ),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := halfLine)).ae h0] with z h1 h2
    refine le_trans ?_ h1
    change ‖profile q ∞ z.2 • f z.1‖ₑ ≤ _
    rw [eNorm_smul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (profile_pos h2).le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by simp))
  · have hr0 : r ≠ 0 := ne_bot_of_gt hr
    rw [weakNormE, ite_eq_right h, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 h
      hf.aestronglyMeasurable]
    exact weakNorm_model_le (ENNReal.toReal_pos hr0 h) hq hr hf.aestronglyMeasurable
      fun n _ => gauge_le_rpow_right hr h

/-- A linear operator is quasi-sublinear with constant one. -/
theorem isQuasiSublinear_of_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure Y} (T : (X → E) →ₗ[ℝ] (Y → F)) (s u : ℝ≥0∞) :
    IsQuasiSublinear s u μ ν T 1 := fun g h _ _ => ae_of_all _ fun y => by
  rw [map_add, ENNReal.coe_one, one_mul]
  exact eNorm_add_le _ _

/-- **Extremality of the model operator.** The tail of every quasi-sublinear operator of weak types
`(q, q)` and `(r, r)` with constants one is dominated by the tail of the model operator. -/
theorem tail_le_tail_model [ENorm F] {ν : Measure Y} {T : (X → E) → Y → F} {K : ℝ≥0} (hq : 0 < q)
    (hr : ENNReal.ofReal q < r) (hT : IsQuasiSublinear (ENNReal.ofReal q) r μ ν T K)
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T 1) (hTr : IsWeakType r μ ν T 1)
    (hf : AEStronglyMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    tail ν (T f) (2 * K * t) ≤ tail (μ.prod halfLine) (model X E q r f) t := by
  have hr0 : r ≠ 0 := ne_bot_of_gt hr
  have key : tail (μ.prod halfLine) (model X E q r f) t =
      ENNReal.ofReal (((1 : ℝ≥0) / t) ^ q) * ∫⁻ x, ‖high t f x‖ₑ ^ q ∂μ +
      if r = ∞ then 0 else
        ENNReal.ofReal (((1 : ℝ≥0) / t) ^ r.toReal) * ∫⁻ x, ‖low t f x‖ₑ ^ r.toReal ∂μ := by
    have h1 : ∀ s : ℝ, 0 < s → ∀ e : E, ENNReal.ofReal (((1 : ℝ≥0) / t) ^ s) * ‖e‖ₑ ^ s =
        ENNReal.ofReal ((‖e‖ / t) ^ s) := fun s hs e => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (norm_nonneg _),
        NNReal.coe_one, one_div_mul_eq_div]
    have h2 : ∀ x, ENNReal.ofReal t < ‖f x‖ₑ ↔ 1 < ‖f x‖ / t := fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, one_lt_div ht]
    rw [tail_model hq hr hf ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    split_ifs with h
    · rw [add_zero]
      refine lintegral_congr fun x => ?_
      rw [enorm_high, gauge, ite_eq_left h]
      by_cases hx : ENNReal.ofReal t < ‖f x‖ₑ
      · rw [ite_eq_left hx, ite_eq_left ((h2 x).1 hx), h1 q hq]
      · rw [ite_eq_right hx, ite_eq_right (mt (h2 x).2 hx), ENNReal.zero_rpow_of_pos hq, mul_zero,
          ENNReal.ofReal_zero]
    · have hR := ENNReal.toReal_pos hr0 h
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left'
        (((aestronglyMeasurable_high hf t).eNorm.pow_const q).const_mul _)]
      refine lintegral_congr fun x => ?_
      rw [enorm_high, enorm_low, gauge, ite_eq_right h]
      by_cases hx : ENNReal.ofReal t < ‖f x‖ₑ
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left ((h2 x).1 hx), h1 q hq, ENNReal.zero_rpow_of_pos hR,
          mul_zero, add_zero]
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (mt (h2 x).2 hx), h1 _ hR, ENNReal.zero_rpow_of_pos hq,
          mul_zero, zero_add]
  by_cases htop : tail (μ.prod halfLine) (model X E q r f) t = ∞
  · rw [htop]; exact le_top
  have hc : ∀ s : ℝ, ENNReal.ofReal (((1 : ℝ≥0) / t) ^ s) ≠ 0 := fun s => by
    have : 0 < ((1 : ℝ≥0) / t : ℝ) ^ s := by rw [NNReal.coe_one]; positivity
    simpa using this
  rw [key]
  rw [key] at htop
  refine tail_operator_le hq hr0 hT hTq hTr ht (fun _ => by simp) ?_ ?_
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hq)
      ENNReal.ofReal_ne_top (aestronglyMeasurable_high hf t), ENNReal.toReal_ofReal hq.le]
    refine lt_top_iff_ne_top.2 fun h => htop ?_
    rw [h, ENNReal.mul_top (hc q), top_add]
  · rw [memLp_iff]
    by_cases h : r = ∞
    · subst h
      rw [eLpNorm_exponent_top (aestronglyMeasurable_low hf t)]
      exact (essSup_le_of_ae_le _ (ae_of_all _ (enorm_low_le_ofReal t f))).trans_lt
        ENNReal.ofReal_lt_top
    · rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 h (aestronglyMeasurable_low hf t)]
      refine lt_top_iff_ne_top.2 fun h' => htop ?_
      rw [ite_eq_right h, h', ENNReal.mul_top (hc _), add_top]

/-! ### The lower bound -/

theorem gauge_mul_le_tail_model (hq : 0 < q) (hr : ENNReal.ofReal q < r)
    (hf : AEStronglyMeasurable f μ) {t a m : ℝ} (ht : 0 < t) (ha : 0 < a)
    (h : ENNReal.ofReal m ≤ μ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ}) :
    ENNReal.ofReal (gauge q r (a / t) * m) ≤ tail (μ.prod halfLine) (model X E q r f) t := by
  rw [tail_model hq hr hf ht, ENNReal.ofReal_mul (gauge_nonneg (by positivity))]
  refine (mul_le_mul_right h _).trans ?_
  have hs : NullMeasurableSet {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} μ :=
    nullMeasurableSet_le aemeasurable_const hf.eNorm
  rw [← lintegral_indicator_const₀ hs]
  refine lintegral_mono fun x => ?_
  by_cases hx : ENNReal.ofReal a ≤ ‖f x‖ₑ
  swap
  · rw [indicator_of_notMem (show x ∉ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} from hx)]
    exact zero_le
  rw [indicator_of_mem (show x ∈ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} from hx)]
  refine ENNReal.ofReal_le_ofReal (gauge_mono hq (by positivity) ?_)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hx
  gcongr

/-- If the levels `a` and `a / b` of `f` are attained on sets of measure at least `a^(-p)` and
`(a / b)^(-p)`, then at all levels in `[a / b, a)` the model operator is large. -/
theorem le_weakFun_model {p : ℝ} (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hf : AEStronglyMeasurable f μ) {a b t : ℝ} (ha : 0 < a) (hb : 1 < b) (ht1 : a / b ≤ t)
    (ht2 : t < a) (h1 : ENNReal.ofReal (a ^ (-p)) ≤ μ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ})
    (h2 : ENNReal.ofReal ((a / b) ^ (-p)) ≤ μ {x | ENNReal.ofReal (a / b) ≤ ‖f x‖ₑ}) :
    ENNReal.ofReal (b ^ (-theta q p r)) ≤ weakFun p (μ.prod halfLine) (model X E q r f) t := by
  have hp := hq.trans hqp
  have hb0 : 0 < b := by linarith
  have hab : 0 < a / b := by positivity
  have ht : 0 < t := hab.trans_le ht1
  have hqr : ENNReal.ofReal q < r := (ENNReal.ofReal_le_ofReal hqp.le).trans_lt hr
  suffices h : ENNReal.ofReal (t ^ (-p) * b ^ (-(theta q p r * p))) ≤
      tail (μ.prod halfLine) (model X E q r f) t by
    have h' := mul_le_mul_right (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p))
      (ENNReal.ofReal t)
    refine le_trans (le_of_eq ?_) h'
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul ht.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le, ← Real.rpow_mul hb0.le,
      show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one, ← mul_assoc,
      mul_inv_cancel₀ ht.ne', one_mul]
    congr 2
    field_simp
  obtain ⟨u, rfl⟩ : ∃ u, a = Real.exp u := ⟨_, (Real.exp_log ha).symm⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = Real.exp v := ⟨_, (Real.exp_log hb0).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, t = Real.exp w := ⟨_, (Real.exp_log ht).symm⟩
  rw [← Real.exp_sub, Real.exp_le_exp] at ht1
  rw [Real.exp_lt_exp] at ht2
  rw [← Real.exp_sub] at h2
  have hv : 0 < v := Real.one_lt_exp_iff.1 hb
  have hG : gauge q r (Real.exp u / Real.exp w) = Real.exp ((u - w) * q) := by
    rw [gauge, ← Real.exp_sub, ite_eq_left (Real.one_lt_exp_iff.2 (by linarith)), ← Real.exp_mul]
  have T1 := gauge_mul_le_tail_model hq hqr hf ht ha h1
  have T2 := gauge_mul_le_tail_model hq hqr hf ht (Real.exp_pos _) h2
  rw [hG, ← Real.exp_mul, ← Real.exp_add] at T1
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  have hpq := sub_pos.2 hqp
  by_cases h : r = ∞
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) T1
    rw [theta, ite_eq_left h, div_mul_cancel₀ _ hp.ne']
    nlinarith [mul_nonneg hpq.le (sub_nonneg.2 ht1)]
  · have hrp := lt_toReal hr h
    have hG' : gauge q r (Real.exp (u - v) / Real.exp w) = Real.exp ((u - v - w) * r.toReal) := by
      rw [gauge, ← Real.exp_sub, ite_eq_right (by rw [Real.one_lt_exp_iff]; linarith), ite_eq_right h,
        ← Real.exp_mul]
    rw [hG', ← Real.exp_mul, ← Real.exp_add] at T2
    rw [theta, ite_eq_right h]
    set R := r.toReal
    have h1' : 0 < R - p := by linarith
    have h2' : 0 < R - q := by linarith
    have e : v * -((p - q) * (R - p) / (p * (R - q)) * p) = -(v * (R - p) / (R - q)) * (p - q) := by
      field_simp
    have e' : v * -((p - q) * (R - p) / (p * (R - q)) * p) =
        -(v * (R - p)) + v * (R - p) / (R - q) * (R - p) := by
      field_simp; ring
    rcases le_total (u - w) (v * (R - p) / (R - q)) with hs | hs
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) T1
      rw [e]
      nlinarith [mul_nonneg hpq.le (sub_nonneg.2 hs)]
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) T2
      rw [e']
      nlinarith [mul_nonneg h1'.le (sub_nonneg.2 hs)]

end model

end AsymptoticMarcinkiewicz
