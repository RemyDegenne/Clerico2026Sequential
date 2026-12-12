/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# §6: bounded multivariate mean

On the closed unit ball of `ℝ^d`, with `Φ` the inclusion and `S` the closed ball of radius
`ε ∈ [0, 1)`: the effective domain is the whole ball, the support function is `ε ‖λ‖`, the bets
form the closed ball of radius `1 / (1 + ε)`, the affine e-variables are `1 + ⟪λ, x⟫ - ε ‖λ‖`, and
every bet is maximal [Cle26b, §6, bounded multivariate mean].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Bounded multivariate mean** [Cle26b, §6]. -/
theorem example_bounded_mean {d : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let Φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ x
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ε
    effectiveDomain Φ S = univ ∧ (∀ l, meanSupport Φ S l = ((ε * ‖l‖ : ℝ) : EReal)) ∧
      meanBets Φ S = Metric.closedBall 0 (1 + ε)⁻¹ ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x =
        ENNReal.ofReal (1 + ⟪l, (x : EuclideanSpace ℝ (Fin d))⟫ - ε * ‖l‖)) ∧
      maximalBets Φ S = meanBets Φ S := by
  sorry

end Clerico2026Sequential
