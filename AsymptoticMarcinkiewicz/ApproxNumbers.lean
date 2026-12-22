import AsymptoticMarcinkiewicz.Interpolation

/-!
# Approximation numbers of operators on Hilbert spaces

If the images of the vectors of a Hilbert basis `e` under `A` are pairwise orthogonal, the
approximation numbers of `A` have the same distribution as the numbers `‖A (e i)‖`. Every compact
operator has such a basis, consisting of eigenvectors of `A* A`.
-/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal InnerProductSpace

universe u v

namespace AsymptoticMarcinkiewicz

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The distance of `A` to the operators of rank at most `n`. In the usual numbering, which starts
from one, this is the approximation number with index `n + 1`. -/
noncomputable def approxNumber (A : H₁ →L[𝕜] H₂) (n : ℕ) : ℝ :=
  ⨅ F : {F : H₁ →L[𝕜] H₂ // LinearMap.rank (F : H₁ →ₗ[𝕜] H₂) ≤ n}, ‖A - F.1‖

instance nonempty_rank_le (n : ℕ) :
    Nonempty {F : H₁ →L[𝕜] H₂ // LinearMap.rank (F : H₁ →ₗ[𝕜] H₂) ≤ n} :=
  ⟨⟨0, by simp⟩⟩

theorem approxNumber_nonneg (A : H₁ →L[𝕜] H₂) (n : ℕ) : 0 ≤ approxNumber A n :=
  Real.iInf_nonneg fun _ => norm_nonneg _

theorem approxNumber_le (A : H₁ →L[𝕜] H₂) {n : ℕ} (F : H₁ →L[𝕜] H₂)
    (h : LinearMap.rank (F : H₁ →ₗ[𝕜] H₂) ≤ n) : approxNumber A n ≤ ‖A - F‖ :=
  ciInf_le ⟨0, by rintro _ ⟨F, rfl⟩; exact norm_nonneg _⟩
    (⟨F, h⟩ : {F : H₁ →L[𝕜] H₂ // LinearMap.rank (F : H₁ →ₗ[𝕜] H₂) ≤ n})

theorem approxNumber_antitone (A : H₁ →L[𝕜] H₂) : Antitone (approxNumber A) := fun _ _ h =>
  le_ciInf fun F => approxNumber_le A F.1 (F.2.trans (by exact_mod_cast h))

theorem approxNumber_le_norm (A : H₁ →L[𝕜] H₂) (n : ℕ) : approxNumber A n ≤ ‖A‖ := by
  simpa using approxNumber_le A (n := n) 0 (by simp)

/-- An operator of finite rank is compact. -/
theorem isCompactOperator_of_rank_le (F : H₁ →L[𝕜] H₂) {n : ℕ}
    (h : LinearMap.rank (F : H₁ →ₗ[𝕜] H₂) ≤ n) : IsCompactOperator F := by
  set V := LinearMap.range (F : H₁ →ₗ[𝕜] H₂)
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt h (Cardinal.natCast_lt_aleph0))
  have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  have h1 := isCompactOperator_of_locallyCompactSpace_dom
    (F.codRestrict V fun x => LinearMap.mem_range_self (F : H₁ →ₗ[𝕜] H₂) x)
  exact h1.clm_comp V.subtypeL

/-- An operator whose approximation numbers tend to zero is compact. -/
theorem isCompactOperator_of_approxNumber [CompleteSpace H₂] (A : H₁ →L[𝕜] H₂)
    (h : Tendsto (approxNumber A) atTop (𝓝 0)) : IsCompactOperator A := by
  have hcl : A ∈ closure {f : H₁ →L[𝕜] H₂ | IsCompactOperator f} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
    obtain ⟨F, hF⟩ := exists_lt_of_ciInf_lt hn
    exact ⟨F.1, isCompactOperator_of_rank_le F.1 F.2, by rwa [dist_eq_norm]⟩
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hcl

/-! ### Pairwise orthogonal images -/

theorem norm_sum_sq_of_orthogonal {v : ι → H₂} (hv : Pairwise fun i j => ⟪v i, v j⟫_𝕜 = 0)
    (s : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 * ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0 : ⟪c a • v a, ∑ i ∈ s, c i • v i⟫_𝕜 = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [inner_smul_left, inner_smul_right, hv (by rintro rfl; exact ha hi), mul_zero, mul_zero]
    have h1 := norm_add_pow_two (𝕜 := 𝕜) (c a • v a) (∑ i ∈ s, c i • v i)
    rw [h0, map_zero, mul_zero, add_zero] at h1
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih, norm_smul, mul_pow]

variable (e : HilbertBasis ι 𝕜 H₁) (A : H₁ →L[𝕜] H₂)

theorem pairwise_basis : Pairwise fun i j => ⟪e i, e j⟫_𝕜 = 0 := fun _ _ h => e.orthonormal.2 h

theorem norm_basis (i : ι) : ‖e i‖ = 1 := e.orthonormal.1 i

variable {e A}

theorem opNorm_le_of_orthogonal (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖A (e i)‖ ≤ c) : ‖A‖ ≤ c := by
  refine A.opNorm_le_bound hc fun x => ?_
  have hx := e.hasSum_repr x
  have h1 : Tendsto (fun s : Finset ι => ‖A (∑ i ∈ s, e.repr x i • e i)‖) atTop (𝓝 ‖A x‖) :=
    (A.continuous.norm.tendsto x).comp hx
  have h2 : Tendsto (fun s : Finset ι => c * ‖∑ i ∈ s, e.repr x i • e i‖) atTop (𝓝 (c * ‖x‖)) :=
    ((continuous_const.mul continuous_norm).tendsto x).comp hx
  refine le_of_tendsto_of_tendsto' h1 h2 fun s => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [map_sum, mul_pow, norm_sum_sq_of_orthogonal (pairwise_basis e)]
  simp only [map_smul]
  rw [norm_sum_sq_of_orthogonal hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_basis, one_pow, mul_one, mul_comm]
  gcongr
  exact h i

/-- The lower bound for approximation numbers. -/
theorem le_approxNumber (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {c : ℝ} (hc : 0 ≤ c)
    {s : Finset ι} (h : ∀ i ∈ s, c ≤ ‖A (e i)‖) {n : ℕ} (hn : n < s.card) :
    c ≤ approxNumber A n := by
  classical
  refine le_ciInf fun ⟨F, hF⟩ => ?_
  let L : (s → 𝕜) →ₗ[𝕜] H₁ := Fintype.linearCombination 𝕜 fun i : s => e i
  have hL : ∀ x, L x = ∑ i ∈ s, (if h : i ∈ s then x ⟨i, h⟩ else 0) • e i := fun x => by
    rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hker : LinearMap.ker ((F : H₁ →ₗ[𝕜] H₂) ∘ₗ L) ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hbot)
    have h2 : LinearMap.rank ((F : H₁ →ₗ[𝕜] H₂) ∘ₗ L) ≤ n :=
      (LinearMap.rank_comp_le_left _ _).trans hF
    have h3 := Module.finrank_le_of_rank_le h2
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hFx : F (L x) = 0 := hx
  set d : ι → 𝕜 := fun i => if h : i ∈ s then x ⟨i, h⟩ else 0 with hd
  have hN : ‖L x‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 := by
    rw [hL, norm_sum_sq_of_orthogonal (pairwise_basis e)]
    exact Finset.sum_congr rfl fun i _ => by simp only [norm_basis, one_pow, mul_one, hd]
  have hAN : ‖A (L x)‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 * ‖A (e i)‖ ^ 2 := by
    rw [hL, map_sum]
    simp only [map_smul]
    exact norm_sum_sq_of_orthogonal hA s d
  have hpos : 0 < ‖L x‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at hN
    refine absurd hN (ne_of_lt ?_)
    rw [zero_pow two_ne_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i.1, i.2, ?_⟩
    have : d i.1 = x i := by simp [hd]
    rw [this]
    have : 0 < ‖x i‖ := norm_pos_iff.2 hi
    positivity
  have h1 : c * ‖L x‖ ≤ ‖A (L x)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hN, hAN, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm]
    gcongr
    exact h i hi
  have h2 : ‖A (L x)‖ ≤ ‖A - F‖ * ‖L x‖ := by
    have := (A - F).le_opNorm (L x)
    rwa [sub_apply, hFx, sub_zero] at this
  exact le_of_mul_le_mul_right (h1.trans h2) hpos

/-- The restriction of `A` to the span of finitely many basis vectors. -/
noncomputable def cut (e : HilbertBasis ι 𝕜 H₁) (A : H₁ →L[𝕜] H₂) (s : Finset ι) : H₁ →L[𝕜] H₂ :=
  ∑ i ∈ s, (innerSL 𝕜 (e i)).smulRight (A (e i))

theorem cut_basis [DecidableEq ι] (s : Finset ι) (j : ι) :
    cut e A s (e j) = if j ∈ s then A (e j) else 0 := by
  have h : ∀ i, ((innerSL 𝕜 (e i)).smulRight (A (e i))) (e j) = if j = i then A (e j) else 0 := by
    intro i
    change ⟪e i, e j⟫_𝕜 • A (e i) = _
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, norm_basis]; simp
    · rw [pairwise_basis e (Ne.symm h), zero_smul]
  rw [cut, sum_apply, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq]

theorem rank_cut_le (s : Finset ι) :
    LinearMap.rank (cut e A s : H₁ →ₗ[𝕜] H₂) ≤ s.card := by
  classical
  have h : LinearMap.range (cut e A s : H₁ →ₗ[𝕜] H₂) ≤
      Submodule.span 𝕜 ((s.image fun i => A (e i) : Finset H₂) : Set H₂) := by
    rintro _ ⟨x, rfl⟩
    change cut e A s x ∈ _
    rw [cut, sum_apply]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
  refine (Submodule.rank_mono h).trans ((rank_span_finset_le _).trans ?_)
  exact_mod_cast Finset.card_image_le

theorem orthogonal_cut (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) (s : Finset ι) :
    Pairwise fun i j => ⟪cut e A s (e i), cut e A s (e j)⟫_𝕜 = 0 := by
  classical
  intro i j h
  simp only [cut_basis]
  split_ifs <;> simp [hA h]

theorem orthogonal_sub_cut (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) (s : Finset ι) :
    Pairwise fun i j => ⟪(A - cut e A s) (e i), (A - cut e A s) (e j)⟫_𝕜 = 0 := by
  classical
  intro i j h
  simp only [sub_apply, cut_basis]
  split_ifs <;> simp [hA h]

/-- The upper bound for approximation numbers. -/
theorem approxNumber_card_le (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {c : ℝ}
    (hc : 0 ≤ c) {s : Finset ι} (h : ∀ i, i ∉ s → ‖A (e i)‖ ≤ c) : approxNumber A s.card ≤ c := by
  classical
  refine (approxNumber_le A (cut e A s) (rank_cut_le s)).trans
    (opNorm_le_of_orthogonal (orthogonal_sub_cut hA s) hc fun i => ?_)
  rw [sub_apply, cut_basis]
  split_ifs with hi
  · simpa using hc
  · simpa using h i hi

/-- The approximation number with index `n` exceeds `t` exactly if more than `n` of the numbers
`‖A (e i)‖` exceed `t`. -/
theorem lt_approxNumber_iff (hA : Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) : t < approxNumber A n ↔ (n : ℕ∞) < {i | t < ‖A (e i)‖}.encard := by
  constructor
  · intro h
    by_contra hcon
    rw [not_lt] at hcon
    have hfin : {i | t < ‖A (e i)‖}.Finite := finite_of_encard_le_coe hcon
    have h1 := approxNumber_card_le hA ht (s := hfin.toFinset) fun i hi => by
      simpa using hi
    have h2 : hfin.toFinset.card ≤ n := by
      rw [hfin.encard_eq_coe_toFinset_card] at hcon
      exact_mod_cast hcon
    exact absurd (h.trans_le ((approxNumber_antitone A h2).trans h1)) (lt_irrefl _)
  · intro h
    obtain ⟨u, hu, hcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h)
    have hfin : u.Finite := finite_of_encard_eq_coe (k := n + 1) (by simpa using hcard)
    have hc : hfin.toFinset.card = n + 1 := by
      rw [hfin.encard_eq_coe_toFinset_card] at hcard
      exact_mod_cast hcard
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hi, hmin⟩ := hfin.toFinset.exists_min_image (fun i => ‖A (e i)‖) hne
    have hti : t < ‖A (e i)‖ := hu (hfin.mem_toFinset.1 hi)
    exact hti.trans_le (le_approxNumber hA (norm_nonneg _) hmin (by omega))

/-- A compact self-adjoint operator has a Hilbert basis of eigenvectors. -/
theorem exists_eigenbasis {𝕜 : Type u} {H : Type v} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {P : H →L[𝕜] H} (hc : IsCompactOperator P)
    (hs : (P : H →ₗ[𝕜] H).IsSymmetric) :
    ∃ (κ : Type (max u v)) (e : HilbertBasis κ 𝕜 H), ∀ i, ∃ μ : 𝕜, P (e i) = μ • e i := by
  let V : 𝕜 → Submodule 𝕜 H := fun μ => End.eigenspace (P : H →ₗ[𝕜] H) μ
  have hmem : ∀ μ x, x ∈ V μ ↔ P x = μ • x := fun μ x => End.mem_eigenspace_iff
  have hcomp : ∀ μ, CompleteSpace (V μ) := fun μ => by
    have : IsClosed (V μ : Set H) := by
      have h : (V μ : Set H) = {x | P x = μ • x} := by ext x; exact hmem μ x
      rw [h]
      exact isClosed_eq P.continuous (continuous_const_smul μ)
    exact this.completeSpace_coe
  choose w b hb using fun μ => exists_hilbertBasis 𝕜 (V μ)
  have hortho : OrthogonalFamily 𝕜 (fun μ => V μ) fun μ => (V μ).subtypeₗᵢ :=
    hs.orthogonalFamily_eigenspaces
  have hon : Orthonormal 𝕜 fun a : Σ μ, w μ => ((b a.1 a.2 : V a.1) : H) :=
    hortho.orthonormal_sigma_orthonormal (v_family := fun μ => (b μ : w μ → V μ))
      fun μ => (b μ).orthonormal
  have hperp : (Submodule.span 𝕜 (range fun a : Σ μ, w μ => ((b a.1 a.2 : V a.1) : H)))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal']
    intro y hy
    have h1 := ((innerSL 𝕜 x).comp (V μ).subtypeL).hasSum ((b μ).hasSum_repr ⟨y, hy⟩)
    refine h1.unique ?_
    convert hasSum_zero with i
    change ⟪x, (((b μ).repr ⟨y, hy⟩ i • (b μ i) : V μ) : H)⟫_𝕜 = 0
    rw [Submodule.coe_smul, inner_smul_right,
      hx _ (Submodule.subset_span ⟨(⟨μ, i⟩ : Σ μ, w μ), rfl⟩), mul_zero]
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot hon hperp, fun i => ⟨i.1, ?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (hmem _ _).1 (b i.1 i.2).2

/-- A compact operator has a Hilbert basis with pairwise orthogonal images. -/
theorem exists_orthogonal_basis {𝕜 : Type u} {H : Type v} {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [CompleteSpace H] [CompleteSpace G] {A : H →L[𝕜] G} (hA : IsCompactOperator A) :
    ∃ (κ : Type (max u v)) (e : HilbertBasis κ 𝕜 H),
      Pairwise fun i j => ⟪A (e i), A (e j)⟫_𝕜 = 0 := by
  have hs : (((ContinuousLinearMap.adjoint A).comp A : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric := by
    intro x y
    change ⟪ContinuousLinearMap.adjoint A (A x), y⟫_𝕜 = ⟪x, ContinuousLinearMap.adjoint A (A y)⟫_𝕜
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨κ, e, he⟩ := exists_eigenbasis (hA.clm_comp (ContinuousLinearMap.adjoint A)) hs
  refine ⟨κ, e, fun i j hij => ?_⟩
  obtain ⟨μ, hμ⟩ := he i
  have h1 : ContinuousLinearMap.adjoint A (A (e i)) = μ • e i := hμ
  rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_smul_left, pairwise_basis e hij, mul_zero]

end AsymptoticMarcinkiewicz
