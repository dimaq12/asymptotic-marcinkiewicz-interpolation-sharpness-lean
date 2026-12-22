import AsymptoticMarcinkiewicz.Interpolation

/-!
# The upper limit as a quotient quasi-norm

The upper limit of `t * μ {‖f‖ > t} ^ (1 / p)` is the distance of `f` to the functions for which the
corresponding limit vanishes. The same argument gives the bound for the upper limit with the
constant `K A`, where `A` is a bound for the operator on weak `L^p`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AsymptoticMarcinkiewicz

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [ENorm F]
  {μ : Measure X} {ν : Measure Y} {p : ℝ}

/-- A summand with vanishing upper limit does not contribute to the upper limit. -/
theorem upperLimit_le_of_le_add (hp : 0 < p) {G U V : Y → F} {K : ℝ≥0} (hK : 0 < K)
    (h : ∀ᵐ y ∂ν, ‖G y‖ₑ ≤ K * (‖U y‖ₑ + ‖V y‖ₑ)) {ω : Endpoint} (hU : upperLimit p ω ν U = 0)
    (hV : weakNorm p ν V ≠ ∞) : upperLimit p ω ν G ≤ K * weakNorm p ν V := by
  set N := (weakNorm p ν V).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have main : ∀ ε : ℝ, 0 < ε → upperLimit p ω ν G ≤
      ENNReal.ofReal (K * (1 + ε) * (ε ^ p + N ^ p) ^ (1 / p)) := by
    intro ε hε
    have hev : ∀ᶠ s in ω.filter, weakFun p ν U s < ENNReal.ofReal (ε * ε) := by
      refine eventually_lt_of_limsup_lt ?_ (by isBoundedDefault)
      change upperLimit p ω ν U < _
      rw [hU]
      exact ENNReal.ofReal_pos.2 (by positivity)
    have hc : 0 < ε * (K * (1 + ε) : ℝ)⁻¹ := by positivity
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [(ω.tendsto_mul hc).eventually hev, ω.eventually_pos] with t ht ht0
    set s := (K * (1 + ε) : ℝ)⁻¹ * t with hs
    have hs0 : 0 < s := by positivity
    have hst : t = K * (1 + ε) * s := by rw [hs]; field_simp
    rw [mul_assoc, ← hs] at ht
    have h1 := tail_le_of_weakFun_le hp (by positivity) (by positivity) ht.le
    have h2 : tail ν V s ≤ ENNReal.ofReal (s ^ (-p) * N ^ p) :=
      tail_le_of_weakFun_le hp hs0 hN0 ((weakFun_le_weakNorm hs0).trans_eq
        (ENNReal.ofReal_toReal hV).symm)
    have h3 := (tail_le_add h (a := ε * s) (b := s) (by positivity) hs0.le).trans (add_le_add h1 h2)
    have h4 : (ε * s) ^ (-p) * (ε * ε) ^ p = s ^ (-p) * ε ^ p := by
      rw [Real.mul_rpow hε.le hs0.le, Real.mul_rpow hε.le hε.le, Real.rpow_neg hε.le]
      have : ε ^ p ≠ 0 := by positivity
      field_simp
    rw [h4, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add] at h3
    have h5 := weakFun_mul_le (ν := ν) (g := G) (Λ := K * (1 + ε)) hp (by positivity) hs0
      (by positivity : 0 ≤ ε ^ p + N ^ p) (by
        rwa [show (K : ℝ) * (1 + ε) * s = K * (ε * s + s) by ring])
    rwa [← hst] at h5
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * (1 + ε) * (ε ^ p + N ^ p) ^ (1 / p)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (K * (1 + 0) * ((0 : ℝ) ^ p + N ^ p) ^ (1 / p)))) := by
    refine (ENNReal.continuous_ofReal.comp ((continuous_const.mul
      (continuous_const.add continuous_id)).mul ((Real.continuous_rpow_const
        (by positivity)).comp ((Real.continuous_rpow_const hp.le).add
          continuous_const)))).continuousWithinAt
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono main)).trans (le_of_eq ?_)
  rw [Real.zero_rpow hp.ne', zero_add, add_zero, mul_one, ← Real.rpow_mul hN0,
    mul_one_div_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, hN, ENNReal.ofReal_toReal hV]

/-- If `G` is in weak `L^s` with `s < p`, the upper limit for `t → 0` vanishes. -/
theorem upperLimit_zero_eq_zero {s : ℝ} (hs : 0 < s) (hsp : s < p) {G : Y → F}
    (h : weakNorm s ν G ≠ ∞) : upperLimit p .zero ν G = 0 := by
  have hp := hs.trans hsp
  set N := (weakNorm s ν G).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have key : ∀ t : ℝ, 0 < t → weakFun p ν G t ≤ ENNReal.ofReal ((t ^ (p - s) * N ^ s) ^ (1 / p)) := by
    intro t ht
    refine weakFun_le_of_tail_le hp ht (by positivity) ((tail_le_of_weakFun_le hs ht hN0
      ((weakFun_le_weakNorm ht).trans_eq (ENNReal.ofReal_toReal h).symm)).trans_eq ?_)
    rw [← mul_assoc, ← Real.rpow_add ht]
    congr 3; ring
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal ((t ^ (p - s) * N ^ s) ^ (1 / p))) (𝓝 0)
      (𝓝 (ENNReal.ofReal (((0 : ℝ) ^ (p - s) * N ^ s) ^ (1 / p)))) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp
      ((Real.continuous_rpow_const (by linarith)).mul continuous_const))).tendsto 0
  rw [Real.zero_rpow (by linarith : p - s ≠ 0), zero_mul, Real.zero_rpow (by positivity),
    ENNReal.ofReal_zero] at hlim
  refine le_antisymm ((limsup_le_limsup (Endpoint.zero.eventually_pos.mono key)).trans
    ((hlim.mono_left nhdsWithin_le_nhds).limsup_eq).le) zero_le

/-- If `G` is in weak `L^s` with `p < s ≤ ∞`, the upper limit for `t → ∞` vanishes. -/
theorem upperLimit_infty_eq_zero {s : ℝ≥0∞} (hp : 0 < p) (hsp : ENNReal.ofReal p < s) {G : Y → F}
    (h : weakNormE s ν G ≠ ∞) : upperLimit p .infty ν G = 0 := by
  by_cases hs : s = ∞
  · rw [weakNormE, ite_eq_left hs] at h
    have : ∀ᶠ t in Endpoint.infty.filter, weakFun p ν G t = 0 := by
      filter_upwards [eventually_ge_atTop (eLpNormEssSup G ν).toReal] with t ht
      have h1 : eLpNormEssSup G ν ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal h]; exact ENNReal.ofReal_le_ofReal ht
      have h2 : tail ν G t = 0 := tail_eq_zero_of_essSup_le h1
      rw [weakFun, h2, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact (limsup_congr this).trans (limsup_const 0)
  · rw [weakNormE, ite_eq_right hs] at h
    have hsp' := lt_toReal hsp hs
    set u := s.toReal
    have hu := hp.trans hsp'
    set N := (weakNorm u ν G).toReal
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    have key : ∀ t : ℝ, 0 < t →
        weakFun p ν G t ≤ ENNReal.ofReal ((t ^ (-(u - p)) * N ^ u) ^ (1 / p)) := by
      intro t ht
      refine weakFun_le_of_tail_le hp ht (by positivity) ((tail_le_of_weakFun_le hu ht hN0
        ((weakFun_le_weakNorm ht).trans_eq (ENNReal.ofReal_toReal h).symm)).trans_eq ?_)
      rw [← mul_assoc, ← Real.rpow_add ht]
      congr 3; ring
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal ((t ^ (-(u - p)) * N ^ u) ^ (1 / p))) atTop
        (𝓝 (ENNReal.ofReal ((0 * N ^ u) ^ (1 / p)))) :=
      ((ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))).tendsto _).comp
        ((tendsto_rpow_neg_atTop (sub_pos.2 hsp')).mul_const _)
    rw [zero_mul, Real.zero_rpow (by positivity), ENNReal.ofReal_zero] at hlim
    exact le_antisymm ((limsup_le_limsup (Endpoint.infty.eventually_pos.mono key)).trans
      hlim.limsup_eq.le) zero_le

/-! ### Truncations and the upper limit -/

/-- The part of `f` which is removed near the end `ω`. -/
noncomputable def farPart (ω : Endpoint) (κ : ℝ) (f : X → E) : X → E :=
  match ω with
  | .zero => high κ f
  | .infty => low κ f

/-- The part of `f` which is kept near the end `ω`. -/
noncomputable def nearPart (ω : Endpoint) (κ : ℝ) (f : X → E) : X → E :=
  match ω with
  | .zero => low κ f
  | .infty => high κ f

omit [MeasurableSpace X] in
theorem farPart_add_nearPart (ω : Endpoint) (κ : ℝ) (f : X → E) :
    farPart ω κ f + nearPart ω κ f = f := by
  cases ω
  · exact high_add_low κ f
  · exact (add_comm _ _).trans (high_add_low κ f)

variable {f : X → E}

theorem weakNorm_low_le (hp : 0 < p) (κ : ℝ) : weakNorm p μ (low κ f) ≤ weakNorm p μ f :=
  iSup₂_mono fun t _ => mul_le_mul_right
    (ENNReal.rpow_le_rpow (tail_low_le κ t) (by positivity)) _

theorem weakNorm_high_le (hp : 0 < p) (κ : ℝ) : weakNorm p μ (high κ f) ≤ weakNorm p μ f :=
  iSup₂_mono fun t _ => mul_le_mul_right (ENNReal.rpow_le_rpow ((tail_high_le κ t).trans
    (tail_antitone (le_max_right _ _))) (by positivity)) _

theorem weakNorm_farPart_le (hp : 0 < p) (ω : Endpoint) (κ : ℝ) :
    weakNorm p μ (farPart ω κ f) ≤ weakNorm p μ f := by
  cases ω
  · exact weakNorm_high_le hp κ
  · exact weakNorm_low_le hp κ

/-- The kept parts have weak quasi-norms arbitrarily close to the upper limit. -/
theorem exists_nearPart_le (hp : 0 < p) (ω : Endpoint) {c : ℝ≥0∞} (hc : upperLimit p ω μ f < c) :
    ∃ κ : ℝ, 0 < κ ∧ weakNorm p μ (nearPart ω κ f) ≤ c := by
  have hev : ∀ᶠ t in ω.filter, weakFun p μ f t < c :=
    eventually_lt_of_limsup_lt hc (by isBoundedDefault)
  cases ω with
  | zero =>
    obtain ⟨κ, hκ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    refine ⟨κ, hκ, iSup₂_le fun t ht => ?_⟩
    change weakFun p μ (low κ f) t ≤ c
    rcases lt_or_ge t κ with h | h
    · have h1 : weakFun p μ f t < c := hsub ⟨ht, h⟩
      exact (mul_le_mul_right (ENNReal.rpow_le_rpow (tail_low_le κ t) (by positivity)) _).trans h1.le
    · rw [weakFun, tail_low_eq_zero h, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
      exact zero_le
  | infty =>
    obtain ⟨κ, hκ⟩ := eventually_atTop.1 hev
    refine ⟨max κ 1, by positivity, iSup₂_le fun t ht => ?_⟩
    change weakFun p μ (high (max κ 1) f) t ≤ c
    have h1 := hκ (max (max κ 1) t) ((le_max_left _ _).trans (le_max_left _ _))
    refine le_trans ?_ h1.le
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (ENNReal.rpow_le_rpow (tail_high_le _ t) (by positivity))

theorem upperLimit_farPart (hp : 0 < p) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) {κ : ℝ}
    (hκ : 0 < κ) : upperLimit p ω μ (farPart ω κ f) = 0 := by
  cases ω with
  | zero =>
    have hall := tail_le_of_weakFun_le hp hκ ENNReal.toReal_nonneg
      ((weakFun_le_weakNorm (f := f) (μ := μ) hκ).trans_eq (ENNReal.ofReal_toReal hN).symm)
    set c := (κ ^ (-p) * (weakNorm p μ f).toReal ^ p) with hc
    have key : ∀ t : ℝ, 0 < t →
        weakFun p μ (high κ f) t ≤ ENNReal.ofReal t * ENNReal.ofReal c ^ (1 / p) := fun t ht =>
      mul_le_mul_right (ENNReal.rpow_le_rpow (((tail_high_le κ t).trans
        (tail_antitone (le_max_left _ _))).trans hall) (by positivity)) _
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t * ENNReal.ofReal c ^ (1 / p)) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 * ENNReal.ofReal c ^ (1 / p))) :=
      ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0)
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
    rw [ENNReal.ofReal_zero, zero_mul] at hlim
    exact le_antisymm ((limsup_le_limsup (Endpoint.zero.eventually_pos.mono key)).trans
      ((hlim.mono_left nhdsWithin_le_nhds).limsup_eq).le) zero_le
  | infty =>
    have : ∀ᶠ t in Endpoint.infty.filter, weakFun p μ (low κ f) t = 0 := by
      filter_upwards [eventually_ge_atTop κ] with t ht
      rw [weakFun, tail_low_eq_zero ht, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact (limsup_congr this).trans (limsup_const 0)

/-- The upper limit is the distance to the subspace of functions with vanishing limit. -/
theorem quotient_eq_upperLimit (hp : 0 < p) (hf : AEStronglyMeasurable f μ)
    (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    ⨅ g : {g : X → E // AEStronglyMeasurable g μ ∧ weakNorm p μ g ≠ ∞ ∧ upperLimit p ω μ g = 0},
      weakNorm p μ (f - g.1) = upperLimit p ω μ f := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun ⟨g, _, _, h0⟩ => ?_)
  · obtain ⟨c', hc', hcc⟩ := exists_between hc
    obtain ⟨κ, hκ, h⟩ := exists_nearPart_le hp ω hc'
    refine lt_of_le_of_lt (iInf_le _ ⟨farPart ω κ f, ?_, ne_top_of_le_ne_top hN
      (weakNorm_farPart_le hp ω κ), upperLimit_farPart hp hN ω hκ⟩) (lt_of_le_of_lt ?_ hcc)
    · change weakNorm p μ (f - farPart ω κ f) ≤ c'
      rwa [sub_eq_of_eq_add' (farPart_add_nearPart ω κ f).symm]
    · cases ω
      · exact aestronglyMeasurable_high hf κ
      · exact aestronglyMeasurable_low hf κ
  · change _ ≤ weakNorm p μ (f - g)
    rcases eq_or_ne (weakNorm p μ (f - g)) ∞ with h | h
    · rw [h]; exact le_top
    have := upperLimit_le_of_le_add (ν := μ) (G := f) (U := g) (V := f - g) (K := 1) hp one_pos
      (ae_of_all _ fun x => by
        have : f x = g x + (f - g) x := by simp
        rw [ENNReal.coe_one, one_mul]
        conv_lhs => rw [this]
        exact eNorm_add_le _ _) h0 h
    rwa [ENNReal.coe_one, one_mul] at this

/-- The bound for the upper limit with the constant `K A`, where `A` is a bound for the operator on
weak `L^p`. For sublinear operators, in particular for linear ones, `K = 1`. -/
theorem upperLimit_le_mul_of_bound {T : (X → E) → Y → F} {K Mq Mr A : ℝ≥0} {q : ℝ} {r : ℝ≥0∞}
    (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r) (hK : 0 < K)
    (hT : ∀ g h, AEStronglyMeasurable g μ → AEStronglyMeasurable h μ → weakNorm p μ g ≠ ∞ →
      weakNorm p μ h ≠ ∞ → ∀ᵐ y ∂ν, ‖T (g + h) y‖ₑ ≤ K * (‖T g y‖ₑ + ‖T h y‖ₑ))
    (hTq : IsWeakType (ENNReal.ofReal q) μ ν T Mq) (hTr : IsWeakType r μ ν T Mr)
    (hA : ∀ g, AEStronglyMeasurable g μ → weakNorm p μ g ≠ ∞ →
      weakNorm p ν (T g) ≤ A * weakNorm p μ g)
    (hf : AEStronglyMeasurable f μ) (hN : weakNorm p μ f ≠ ∞) (ω : Endpoint) :
    upperLimit p ω ν (T f) ≤ K * A * upperLimit p ω μ f := by
  have hp := hq.trans hqp
  have hL : upperLimit p ω μ f ≠ ∞ := ne_top_of_le_ne_top hN (upperLimit_le_weakNorm ω)
  have hfar : ∀ κ : ℝ, 0 < κ → AEStronglyMeasurable (farPart ω κ f) μ ∧
      AEStronglyMeasurable (nearPart ω κ f) μ ∧ upperLimit p ω ν (T (farPart ω κ f)) = 0 := by
    intro κ hκ
    cases ω with
    | zero =>
      refine ⟨aestronglyMeasurable_high hf κ, aestronglyMeasurable_low hf κ, ?_⟩
      have hm := memLp_high hf hq hqp hκ hN
      have h := hTq _ hm
      rw [weakNormE, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le] at h
      exact upperLimit_zero_eq_zero hq hqp
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.ne) h)
    | infty =>
      refine ⟨aestronglyMeasurable_low hf κ, aestronglyMeasurable_high hf κ, ?_⟩
      have hm := memLp_low hf hp hr hκ hN
      exact upperLimit_infty_eq_zero hp hr
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.ne) (hTr _ hm))
  have main : ∀ c : ℝ≥0∞, c ≠ ∞ → upperLimit p ω μ f < c →
      upperLimit p ω ν (T f) ≤ K * A * c := by
    intro c hctop hc
    obtain ⟨κ, hκ, h⟩ := exists_nearPart_le hp ω hc
    obtain ⟨m1, m2, h3⟩ := hfar κ hκ
    have hn : weakNorm p μ (nearPart ω κ f) ≠ ∞ := ne_top_of_le_ne_top hctop h
    have h4 := hA _ m2 hn
    have h5 := hT _ _ m1 m2 (ne_top_of_le_ne_top hN (weakNorm_farPart_le hp ω κ)) hn
    rw [farPart_add_nearPart] at h5
    refine (upperLimit_le_of_le_add hp hK h5 h3
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hn) h4)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (h4.trans (mul_le_mul_right h _)) _
  have hlim : Tendsto (fun c : ℝ≥0∞ => (K : ℝ≥0∞) * A * c) (𝓝[>] (upperLimit p ω μ f))
      (𝓝 (K * A * upperLimit p ω μ f)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] (upperLimit p ω μ f)).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 hL⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hL)] with c hc using main c hc.2.ne hc.1

end AsymptoticMarcinkiewicz
