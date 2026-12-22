# Asymptotic Marcinkiewicz interpolation: linear bounds for upper limits and optimal exponents for lower limits

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/asymptotic_marcinkiewicz_interpolation_sharpness.pdf` by Dmitry Serikov.

## Setting

For a function `f` on a measure space, `0 < p < ∞` and `ω ∈ {0, ∞}`, consider the supremum, the lower limit and the upper
limit for `t → ω` of `t · μ(‖f‖ > t)^(1/p)`. T. Hytönen (*Rough spectral asymptotics for commutators of general singular
integrals*, arXiv:2609.30961, Theorem 3.1) proved bounds for the two limits for quasi-sublinear operators of weak types
`(q,q)` and `(r,r)`, `0 < q < p < r ≤ ∞`:

* for lower limits with the power `θ = (p-q)(r-p)/(p(r-q))` of the lower limit of `f` (`θ = (p-q)/p` for `r = ∞`);
* for upper limits with a power `Θ`, which can be taken equal to one if the operator is linear or if `r = ω = ∞`.

The same paper shows that `θ` is optimal for `q = 1`, `r = ∞`, and remarks that the sharpness for other parameters had not been explored.

## Results

* **Upper limits** (`upperLimit_interpolation`). The bound holds with `Θ = 1` for every quasi-sublinear operator, all
  `0 < q < p < r ≤ ∞` and both ends, with an explicit constant. A second version (`upperLimit_le_mul_of_bound`) has the
  constant `K A`, where `A` is a bound for the operator on weak `L^p`.
* **Lower limits** (`lowerLimit_interpolation`). Hytönen's bound with the exponent `θ` and an explicit constant; also the
  classical bound for suprema (`weakNorm_interpolation`).
* **Optimality of `θ`** (`theta_optimal`). For every pair `0 < q < r ≤ ∞` the linear operator
  `f ↦ f(x) min(y^(-1/q), y^(-1/r))` from functions on `(0,∞)` to functions on `(0,∞)²` has weak types `(q,q)` and `(r,r)`
  with constants one, and for all `p` between `q` and `r` and both ends no exponent larger than `θ` is possible. For `t → 0`
  the same holds for operators on sequences (`theta_optimal_sequence`).
* **Extremality** (`tail_le_tail_model`). The tail of every quasi-sublinear operator with weak type constants one is dominated
  by the tail of this operator, with a factor `2K` in the level.
* **Quotients** (`quotient_eq_upperLimit`). The upper limit is the distance to the functions with vanishing limit; this is
  Lemma 3.18 of the paper of Hytönen.
* **Schatten classes** (`schatten_interpolation`). The bounds for operators defined on operators between Hilbert spaces, with
  `n^(1/p) aₙ(A)` in place of the function above; the bound for upper limits is again linear.

## Scope

All numbered statements other than the remarks are formalised in Lean 4 with Mathlib; the formal statements have no hypotheses
beyond those stated in the text.

* An operator is an arbitrary map from functions to functions. Quasi-sublinearity is assumed for sums of a function in `L^q`
  and a function in `L^r`, almost everywhere; no inequality for infinite sums and no measurability of the image is assumed.
* The function `f` is assumed to have finite weak quasi-norm.
* "Optimal" means that the exponent cannot be increased in an inequality of the given form which holds for all operators with
  the given weak types. For a particular operator a larger exponent may be possible.
* The remarks of the paper are not formalised. This includes the optimality of `θ` for linear operators on Schatten classes for
  `q ≥ 1`. For `q < 1` this question is left open.
* The commutator results of arXiv:2609.30961 are not treated. For that application any positive exponent is sufficient, as is
  noted there.

## Modules

| Module | Content |
|---|---|
| `WeakNorm` | tails, weak quasi-norms, lower and upper limits, estimates for truncations |
| `Core` | the bounds for the limits and the supremum, from an estimate for truncations |
| `Interpolation` | quasi-sublinear operators, the interpolation theorems |
| `Quotient` | the upper limit as a quotient quasi-norm |
| `Model` | the extremal linear operator |
| `Sharpness` | step functions and step sequences, optimality |
| `ApproxNumbers` | approximation numbers, adapted Hilbert bases of compact operators |
| `Schatten` | Schatten classes, the interpolation theorem for them |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_asymptotic_marcinkiewicz_sharpness.py` tests formulas and inequalities of the paper in floating-point
arithmetic and writes `scripts/asymptotic_marcinkiewicz_sharpness_verification.json`.

## Related formalisations

The classical Marcinkiewicz interpolation theorem has been formalised in the Carleson project
(`fpvandoorn/carleson`) and, with explicit constants and for weak `L^p` targets, in `TauCetiProject/TauCeti`; neither contains
the asymptotic versions. `TauCetiProject/TauCeti` also contains approximation numbers of bounded operators
(`ContinuousLinearMap.singularValue`), their characterisation via a Hilbert basis with pairwise orthogonal images, and the
Schatten ideals for `p ≥ 1`, while Mathlib contains finite-dimensional singular values (`LinearMap.singularValues`). The
present development is independent of both libraries and proves what it needs directly.

## License

Apache-2.0.
