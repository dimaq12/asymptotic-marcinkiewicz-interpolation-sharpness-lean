import AsymptoticMarcinkiewicz.ApproxNumbers

/-!
# Asymptotic interpolation for operators on Schatten classes

The domain consists of operators between Hilbert spaces, the spaces `L^q`, `L^r` and weak `L^p` being
replaced by the corresponding classes defined by approximation numbers.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace AsymptoticMarcinkiewicz

/-! ### Decreasing sequences -/

/-- The quantity `(n + 1) ^ (1 / p) * a n`. -/
noncomputable def scaled (p : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p) * a n)

section sequences
variable {p : ℝ} {a : ℕ → ℝ}

/-- The number of terms above a level. -/
theorem exists_count (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, (∀ n, t < a n ↔ n < N) ∧ tail Measure.count a t = N := by
  classical
  have hex : ∃ n, a n ≤ t := (h0.eventually_lt_const ht).exists.imp fun _ => le_of_lt
  have h1 : ∀ n, t < a n ↔ n < Nat.find hex := by
    intro n
    constructor
    · intro h
      by_contra hn
      exact absurd ((ha (not_lt.1 hn)).trans (Nat.find_spec hex)) (not_le.2 h)
    · exact fun h => not_le.1 (Nat.find_min hex h)
  refine ⟨Nat.find hex, h1, ?_⟩
  have h2 : {n | ENNReal.ofReal t < ‖a n‖ₑ} = (Finset.range (Nat.find hex) : Set ℕ) := by
    ext n
    have h3 : 0 ≤ a n := ha.le_of_tendsto h0 n
    change ENNReal.ofReal t < ‖a n‖ₑ ↔ _
    rw [Real.eNorm_of_nonneg h3, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, h1 n,
      Finset.coe_range, mem_Iio]
  rw [tail, h2, Measure.count_apply_finset, Finset.card_range]

theorem weakFun_count {N : ℕ} {t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : tail Measure.count a t = N) :
    weakFun p Measure.count a t = ENNReal.ofReal ((N : ℝ) ^ (1 / p) * t) := by
  rw [weakFun, h, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by positivity), ← ENNReal.ofReal_mul ht.le, mul_comm]

theorem weakFun_le_scaled (hp : 0 < p) {N : ℕ} {t : ℝ} (ht : 0 < t)
    (h1 : ∀ n, t < a n ↔ n < N) (h : tail Measure.count a t = N) (hN : N ≠ 0) :
    weakFun p Measure.count a t ≤ scaled p a (N - 1) := by
  have h2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [weakFun_count hp ht h, scaled, h2]
  have := (h1 (N - 1)).2 (by omega)
  gcongr

theorem weakNorm_le_scaled (hp : 0 < p) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    weakNorm p Measure.count a ≤ ⨆ n, scaled p a n := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨N, h1, h2⟩ := exists_count ha h0 ht
  rcases eq_or_ne N 0 with rfl | hN
  · rw [weakFun_count hp ht h2]
    simp [hp.ne']
  · exact (weakFun_le_scaled hp ht h1 h2 hN).trans (le_iSup _ _)

theorem eventually_const_mul_lt (c : ℝ) {l : ℝ≥0∞} (hl : 0 < l) :
    ∀ᶠ t in Endpoint.zero.filter, ENNReal.ofReal (c * t) < l := by
  have h : Tendsto (fun t : ℝ => ENNReal.ofReal (c * t)) (𝓝 0) (𝓝 (ENNReal.ofReal (c * 0))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const_mul c)).tendsto 0
  rw [mul_zero, ENNReal.ofReal_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const hl

theorem upperLimit_le_scaled (hp : 0 < p) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    upperLimit p .zero Measure.count a ≤ limsup (scaled p a) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun l hl => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hl (by isBoundedDefault))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_const_mul_lt ((n₀ : ℝ) ^ (1 / p)) (zero_le.trans_lt hl),
    Endpoint.zero.eventually_pos] with t h3 ht
  obtain ⟨N, h1, h2⟩ := exists_count ha h0 ht
  rcases le_or_gt N n₀ with h | h
  · rw [weakFun_count hp ht h2]
    refine le_trans ?_ h3.le
    gcongr
  · exact (weakFun_le_scaled hp ht h1 h2 (by omega)).trans (hn₀ _ (by omega)).le

theorem lowerLimit_le_scaled (hp : 0 < p) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    lowerLimit p .zero Measure.count a ≤ liminf (scaled p a) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun l hl => ?_
  refine liminf_le_of_frequently_le' ?_
  by_cases hpos : ∀ n, 0 < a n
  · have h1 : Tendsto a atTop Endpoint.zero.filter :=
      tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
    refine h1.frequently ((frequently_lt_of_liminf_lt (by isBoundedDefault) hl).mono ?_)
    intro n hn
    refine le_trans ?_ hn.le
    obtain ⟨N, h2, h3⟩ := exists_count ha h0 (hpos n)
    have h4 : N ≤ n := by
      by_contra h
      exact lt_irrefl _ ((h2 n).2 (not_le.1 h))
    rw [weakFun_count hp (hpos n) h3, scaled]
    have h5 : (N : ℝ) ≤ n + 1 := by exact_mod_cast h4.trans (Nat.le_succ n)
    have := (hpos n).le
    gcongr
  · obtain ⟨n₀, hn₀⟩ := not_forall.1 hpos
    refine Eventually.frequently ?_
    filter_upwards [eventually_const_mul_lt ((n₀ : ℝ) ^ (1 / p)) (zero_le.trans_lt hl),
      Endpoint.zero.eventually_pos] with t h3 ht
    obtain ⟨N, h1, h2⟩ := exists_count ha h0 ht
    have h : N ≤ n₀ := by
      by_contra h
      exact hn₀ (ht.trans ((h1 n₀).2 (not_le.1 h)))
    rw [weakFun_count hp ht h2]
    refine le_trans ?_ h3.le
    gcongr

theorem tendsto_zero_of_scaled (hp : 0 < p) (h0 : ∀ n, 0 ≤ a n) (h : ⨆ n, scaled p a n ≠ ∞) :
    Tendsto a atTop (𝓝 0) := by
  set S := (⨆ n, scaled p a n).toReal
  have h1 : ∀ n : ℕ, a n ≤ S * ((n : ℝ) + 1) ^ (-(1 / p)) := by
    intro n
    have h2 : ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p) * a n) ≤ ENNReal.ofReal S := by
      rw [ENNReal.ofReal_toReal h]; exact le_iSup (scaled p a) n
    rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  have h2 : Tendsto (fun n : ℕ => S * ((n : ℝ) + 1) ^ (-(1 / p))) atTop (𝓝 (S * 0)) :=
    ((tendsto_rpow_neg_atTop (one_div_pos.2 hp)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul S
  rw [mul_zero] at h2
  exact squeeze_zero h0 h1 h2

end sequences

/-! ### Schatten classes -/

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The Schatten quasi-norm for `0 < s ≤ ∞`; for `s = ∞` it is the operator norm. -/
noncomputable def schattenNorm (s : ℝ≥0∞) (A : H₁ →L[𝕜] H₂) : ℝ≥0∞ :=
  if s = ∞ then ‖A‖ₑ else (∑' n, ‖approxNumber A n‖ₑ ^ s.toReal) ^ (1 / s.toReal)

/-- The Schatten class: compact operators with finite Schatten quasi-norm. -/
def MemSchatten (s : ℝ≥0∞) (A : H₁ →L[𝕜] H₂) : Prop := IsCompactOperator A ∧ schattenNorm s A ≠ ∞

/-- The weak Schatten quasi-norm, the supremum of `n ^ (1 / p) * aₙ(A)` over `n ≥ 1`. -/
noncomputable def schattenWeakNorm (p : ℝ) (A : H₁ →L[𝕜] H₂) : ℝ≥0∞ :=
  ⨆ n, scaled p (approxNumber A) n

variable {Y F : Type*} [MeasurableSpace Y] [ENorm F]

/-- Boundedness from the Schatten class `S^s` to weak `L^s(ν)` with constant `M`. -/
def IsSchattenWeakType (s : ℝ≥0∞) (ν : Measure Y) (T : (H₁ →L[𝕜] H₂) → Y → F) (M : ℝ≥0) : Prop :=
  ∀ A, MemSchatten s A → weakNormE s ν (T A) ≤ M * schattenNorm s A

/-- Quasi-sublinearity on sums of an operator in `S^q` and an operator in `S^r`. -/
def IsSchattenQuasiSublinear (q r : ℝ≥0∞) (ν : Measure Y) (T : (H₁ →L[𝕜] H₂) → Y → F)
    (K : ℝ≥0) : Prop :=
  ∀ A B, MemSchatten q A → MemSchatten r B → ∀ᵐ y ∂ν, ‖T (A + B) y‖ₑ ≤ K * (‖T A y‖ₑ + ‖T B y‖ₑ)

section basis
variable {ι : Type*} {e : HilbertBasis ι 𝕜 H₁} {A : H₁ →L[𝕜] H₂}

/-- The approximation numbers and the numbers `‖A (e i)‖` have the same distribution. -/
theorem tail_approxNumber [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {t : ℝ} (ht : 0 ≤ t) :
    tail Measure.count (approxNumber A) t = tail Measure.count (fun i => ‖A (e i)‖) t := by
  have h1 : {n | ENNReal.ofReal t < ‖approxNumber A n‖ₑ} =
      {n : ℕ | (n : ℕ∞) < {i | t < ‖A (e i)‖}.encard} := by
    ext n
    change ENNReal.ofReal t < ‖approxNumber A n‖ₑ ↔ _
    rw [Real.eNorm_of_nonneg (approxNumber_nonneg A n),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, lt_approxNumber_iff hA ht]
    rfl
  have h2 : {i | ENNReal.ofReal t < ‖(fun i => ‖A (e i)‖) i‖ₑ} = {i | t < ‖A (e i)‖} := by
    ext i
    change ENNReal.ofReal t < ‖‖A (e i)‖‖ₑ ↔ _
    rw [Real.eNorm_of_nonneg (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
    rfl
  rw [tail, tail, h1, h2, Measure.count_apply (MeasurableSet.of_discrete),
    Measure.count_apply (MeasurableSet.of_discrete)]
  congr 1
  generalize {i | t < ‖A (e i)‖}.encard = N
  induction N using ENat.recTopCoe with
  | top =>
    have : {n : ℕ | (n : ℕ∞) < ⊤} = univ := by ext n; simp
    rw [this, encard_univ, ENat.card_eq_top_of_infinite]
  | coe N =>
    have : {n : ℕ | (n : ℕ∞) < N} = (Finset.range N : Set ℕ) := by ext n; simp
    rw [this, encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem schattenNorm_eq [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {s : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ∞) :
    schattenNorm s A = (∫⁻ i, ‖A (e i)‖ₑ ^ s.toReal ∂Measure.count) ^ (1 / s.toReal) := by
  have hpos := ENNReal.toReal_pos hs hs'
  have h1 : ∫⁻ i, ‖A (e i)‖ₑ ^ s.toReal ∂Measure.count =
      ∫⁻ i, ‖(fun i => ‖A (e i)‖) i‖ₑ ^ s.toReal ∂Measure.count := by simp only [eNorm_norm]
  rw [schattenNorm, ite_eq_right hs', ← lintegral_count, h1,
    lintegral_enorm_rpow (Measurable.of_discrete.aestronglyMeasurable) hpos,
    lintegral_enorm_rpow (Measurable.of_discrete.aestronglyMeasurable) hpos]
  congr 2
  exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    simp only [tail_approxNumber hA ht.le]

end basis

section main
variable [CompleteSpace H₁] [CompleteSpace H₂] {ν : Measure Y} {T : (H₁ →L[𝕜] H₂) → Y → F}
  {K Mq Mr : ℝ≥0} {q p : ℝ} {r : ℝ≥0∞} {A : H₁ →L[𝕜] H₂}

omit [CompleteSpace H₁] in
theorem isCompactOperator_of_schattenWeakNorm (hp : 0 < p) (hA : schattenWeakNorm p A ≠ ∞) :
    IsCompactOperator A :=
  isCompactOperator_of_approxNumber A (tendsto_zero_of_scaled hp (approxNumber_nonneg A) hA)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The decomposition of the operator in the domain gives the bound for truncations. -/
theorem splitBound_schatten (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hT : IsSchattenQuasiSublinear (ENNReal.ofReal q) r ν T K)
    (hTq : IsSchattenWeakType (ENNReal.ofReal q) ν T Mq) (hTr : IsSchattenWeakType r ν T Mr)
    {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {e : HilbertBasis ι 𝕜 H₁}
    (hc : IsCompactOperator A) (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0)
    (hN : weakNorm p Measure.count (fun i => ‖A (e i)‖) ≠ ∞) :
    SplitBound q r Mq Mr (2 * K) Measure.count (fun i => ‖A (e i)‖) ν (T A) := by
  classical
  intro a t ha ht hat
  have hp := hq.trans hqp
  have hr0 : r ≠ 0 := ne_bot_of_gt hr
  set f : ι → ℝ := fun i => ‖A (e i)‖ with hf
  have hfm : AEStronglyMeasurable f Measure.count := Measurable.of_discrete.aestronglyMeasurable
  have hen : ∀ i, ENNReal.ofReal a < ‖f i‖ₑ ↔ a < f i := fun i => by
    rw [Real.eNorm_of_nonneg (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le]
  have hfin : {i | a < f i}.Finite := by
    have h1 : tail Measure.count f a < ∞ :=
      (tail_le_of_weakFun_le hp ha ENNReal.toReal_nonneg ((weakFun_le_weakNorm ha).trans_eq
        (ENNReal.ofReal_toReal hN).symm)).trans_lt ENNReal.ofReal_lt_top
    have h2 : {i | ENNReal.ofReal a < ‖f i‖ₑ} = {i | a < f i} := by ext i; exact hen i
    rw [tail, h2] at h1
    exact Measure.count_apply_lt_top.1 h1
  set s := hfin.toFinset with hs
  have hmem : ∀ i, i ∈ s ↔ ENNReal.ofReal a < ‖f i‖ₑ := fun i => by
    rw [hs, hfin.mem_toFinset, hen]; rfl
  set B := cut e A s with hB
  have hBc : IsCompactOperator B := isCompactOperator_of_rank_le B (rank_cut_le s)
  have hhigh : ∀ i, ‖B (e i)‖ₑ = ‖high a f i‖ₑ := fun i => by
    rw [hB, cut_basis, enorm_high]
    by_cases h : i ∈ s
    · rw [ite_eq_left h, ite_eq_left ((hmem i).1 h), hf, eNorm_norm]
    · rw [ite_eq_right h, ite_eq_right (mt (hmem i).2 h), eNorm_zero]
  have hlow : ∀ i, ‖(A - B) (e i)‖ₑ = ‖low a f i‖ₑ := fun i => by
    rw [sub_apply, hB, cut_basis, enorm_low]
    by_cases h : i ∈ s
    · rw [ite_eq_left h, ite_eq_left ((hmem i).1 h), sub_self, eNorm_zero]
    · rw [ite_eq_right h, ite_eq_right (mt (hmem i).2 h), sub_zero, hf, eNorm_norm]
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hnB : schattenNorm (ENNReal.ofReal q) B =
      (∫⁻ i, ‖high a f i‖ₑ ^ q ∂Measure.count) ^ (1 / q) := by
    rw [schattenNorm_eq (orthogonal_cut hA s) hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le]
    simp only [← hB, hhigh]
  have hmB : MemSchatten (ENNReal.ofReal q) B := by
    refine ⟨hBc, ?_⟩
    have h := (memLp_high hfm hq hqp ha hN).ne
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_high hfm a), ENNReal.toReal_ofReal hq.le, ← hnB] at h
  have hnR : r = ∞ → schattenNorm r (A - B) ≤ ENNReal.ofReal a := fun h => by
    rw [schattenNorm, ite_eq_left h, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal
      (opNorm_le_of_orthogonal (orthogonal_sub_cut hA s) ha.le fun i => ?_)
    have h1 := enorm_low_le_ofReal a f i
    rwa [← hlow, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ha.le] at h1
  have hnR' : r ≠ ∞ → schattenNorm r (A - B) =
      (∫⁻ i, ‖low a f i‖ₑ ^ r.toReal ∂Measure.count) ^ (1 / r.toReal) := fun h => by
    rw [schattenNorm_eq (orthogonal_sub_cut hA s) hr0 h]
    simp only [← hB, hlow]
  have hmR : MemSchatten r (A - B) := by
    refine ⟨hc.sub hBc, ?_⟩
    by_cases h : r = ∞
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnR h)
    · have h' := (memLp_low hfm hp hr ha hN).ne
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 h
        (aestronglyMeasurable_low hfm a), ← hnR' h] at h'
  have h := hT _ _ hmB hmR
  rw [add_sub_cancel] at h
  rw [show 2 * (K : ℝ) * t = K * (t + t) by ring]
  refine (tail_le_add h ht.le ht.le).trans (add_le_add ?_ ?_)
  · have h1 := hTq _ hmB
    rw [weakNormE, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, hnB] at h1
    exact tail_le_of_weakNorm_le hq h1 ht
  · have h1 := hTr _ hmR
    split_ifs with h'
    · rw [weakNormE, ite_eq_left h'] at h1
      have h2 : eLpNormEssSup (T (A - B)) ν ≤ ENNReal.ofReal t := by
        refine h1.trans ((mul_le_mul_right (hnR h') _).trans ?_)
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Mr.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (hat h')
      exact (tail_eq_zero_of_essSup_le h2).le
    · rw [weakNormE, ite_eq_right h', hnR' h'] at h1
      exact tail_le_of_weakNorm_le (ENNReal.toReal_pos hr0 h') h1 ht

/-- **Asymptotic interpolation on Schatten classes.** The lower limit for `t → 0`, with the exponent
`θ`; the upper limit for `t → 0`, with a linear bound; and the vanishing of the limit for
`t → ∞`. -/
theorem schatten_interpolation (hq : 0 < q) (hqp : q < p) (hr : ENNReal.ofReal p < r)
    (hK : 0 < K) (hT : IsSchattenQuasiSublinear (ENNReal.ofReal q) r ν T K)
    (hTq : IsSchattenWeakType (ENNReal.ofReal q) ν T Mq) (hTr : IsSchattenWeakType r ν T Mr)
    (hA : schattenWeakNorm p A ≠ ∞) :
    lowerLimit p .zero ν (T A) ≤ interpConst K q p r Mq Mr *
        (liminf (scaled p (approxNumber A)) atTop ^ theta q p r *
          schattenWeakNorm p A ^ (1 - theta q p r)) ∧
      upperLimit p .zero ν (T A) ≤ interpConst K q p r Mq Mr *
        limsup (scaled p (approxNumber A)) atTop ∧
      upperLimit p .infty ν (T A) = 0 := by
  have hp := hq.trans hqp
  have h0 := tendsto_zero_of_scaled hp (approxNumber_nonneg A) hA
  have hc := isCompactOperator_of_approxNumber A h0
  obtain ⟨ι, e, he⟩ := exists_orthogonal_basis hc
  let : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  set f : ι → ℝ := fun i => ‖A (e i)‖ with hf
  have hfm : AEStronglyMeasurable f Measure.count := Measurable.of_discrete.aestronglyMeasurable
  have hw : ∀ t : ℝ, 0 < t →
      weakFun p Measure.count f t = weakFun p Measure.count (approxNumber A) t := fun t ht => by
    rw [weakFun, weakFun, tail_approxNumber he ht.le]
  have hanti := approxNumber_antitone A
  have hNle : weakNorm p Measure.count f ≤ schattenWeakNorm p A := by
    refine le_trans (iSup₂_mono fun t ht => (hw t ht).le) (weakNorm_le_scaled hp hanti h0)
  have hN : weakNorm p Measure.count f ≠ ∞ := ne_top_of_le_ne_top hA hNle
  have hS := splitBound_schatten hq hqp hr hT hTq hTr hc he hN
  have hK' : 0 < 2 * (K : ℝ) := by positivity
  have hw' : ∀ ω : Endpoint, weakFun p Measure.count f =ᶠ[ω.filter]
      weakFun p Measure.count (approxNumber A) := fun ω => ω.eventually_pos.mono hw
  refine ⟨?_, ?_, ?_⟩
  · refine (hS.lowerLimit_le hq hqp hr Mq.coe_nonneg Mr.coe_nonneg hK' hfm hN .zero).trans ?_
    refine mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (theta_pos hq hqp hr).le)
      (ENNReal.rpow_le_rpow hNle (sub_pos.2 (theta_lt_one hq hqp hr)).le)) _
    exact (liminf_congr (hw' .zero)).trans_le (lowerLimit_le_scaled hp hanti h0)
  · refine (hS.upperLimit_le hq hqp hr Mq.coe_nonneg Mr.coe_nonneg hK' hfm hN .zero).trans ?_
    exact mul_le_mul_right ((limsup_congr (hw' .zero)).trans_le (upperLimit_le_scaled hp hanti h0)) _
  · refine le_antisymm ((hS.upperLimit_le hq hqp hr Mq.coe_nonneg Mr.coe_nonneg hK' hfm hN
      .infty).trans ?_) zero_le
    have h1 : upperLimit p .infty Measure.count f = 0 := by
      have : ∀ᶠ t in Endpoint.infty.filter, weakFun p Measure.count f t = 0 := by
        filter_upwards [eventually_ge_atTop ‖A‖] with t ht
        have h2 : tail Measure.count f t = 0 := by
          rw [tail, show {i | ENNReal.ofReal t < ‖f i‖ₑ} = ∅ from ?_, measure_empty]
          refine eq_empty_of_forall_notMem fun i hi => ?_
          replace hi : ENNReal.ofReal t < ‖‖A (e i)‖‖ₑ := hi
          rw [eNorm_norm, ← ofReal_norm] at hi
          refine absurd hi (not_lt.2 (ENNReal.ofReal_le_ofReal (le_trans ?_ ht)))
          simpa [norm_basis e i] using A.le_opNorm (e i)
        rw [weakFun, h2, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
      exact (limsup_congr this).trans (limsup_const 0)
    rw [h1, mul_zero]

end main

end AsymptoticMarcinkiewicz
