/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# §6: zero mean under a covariance bound

On `ℝ^d`, with `Φ x = (x, x xᵀ)` (matrices as vectors of `ℝ^{d × d}`, with the trace inner
product) and `S = {0} × {M : 0 ⪯ M ⪯ I}`: the effective domain is `ℝ^d`; a pair `(a, A)` is a bet
exactly when the block matrix `[[A_s, a/2], [aᵀ/2, 1 - tr A]]` is positive semidefinite, with
`A_s = (A + Aᵀ) / 2` the symmetric part of `A`; the affine e-variables are
`1 + ⟪a, x⟫ + xᵀ A x - tr A`; and every bet is maximal [Cle26b, §6, zero mean under a covariance
bound]. The paper takes `A` symmetric; a general `A` acts through its symmetric part. The paper's
formula for the support function is not stated.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Zero mean under a covariance bound** [Cle26b, §6]. -/
theorem example_covariance (d : ℕ) :
    let V := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d))
    let mat : EuclideanSpace ℝ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ A (i, j)
    let Φ : EuclideanSpace ℝ (Fin d) → V := fun x ↦
      WithLp.toLp 2 (x, WithLp.toLp 2 fun ij : Fin d × Fin d ↦ x ij.1 * x ij.2)
    let S : Set V :=
      {y | y.ofLp.1 = 0 ∧ (mat y.ofLp.2).PosSemidef ∧ (1 - mat y.ofLp.2).PosSemidef}
    effectiveDomain Φ S = univ ∧
      (∀ l : V, l ∈ meanBets Φ S ↔
        (Matrix.fromBlocks ((2 : ℝ)⁻¹ • (mat l.ofLp.2 + (mat l.ofLp.2).transpose))
        (Matrix.of fun i (_ : Unit) ↦ l.ofLp.1 i / 2) (Matrix.of fun (_ : Unit) j ↦ l.ofLp.1 j / 2)
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ 1 - (mat l.ofLp.2).trace)).PosSemidef) ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x = ENNReal.ofReal
        (1 + ⟪l.ofLp.1, x⟫ + ∑ i, ∑ j, l.ofLp.2 (i, j) * x i * x j - (mat l.ofLp.2).trace)) ∧
      maximalBets Φ S = meanBets Φ S := by
  sorry

end Clerico2026Sequential
