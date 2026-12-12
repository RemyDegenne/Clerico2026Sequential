/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# §6: median

On `ℝ`, with `Φ x = (𝟙{x < q}, 𝟙{x > q})` and `S = (-∞, 1/2]²`, the conditional null says that `q`
is a conditional median. The effective domain is `ℝ`, the support function is `(a + b) / 2` for
`a, b ≥ 0` and `∞` otherwise, the bets are the `(a, b)` with `a, b ≥ 0` and `a + b ≤ 2`, the affine
e-variables are `1 + a (𝟙{x < q} - 1/2) + b (𝟙{x > q} - 1/2)`, and the maximal bets are those
with `a = 0` or `b = 0` [Cle26b, §6, median].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Median** [Cle26b, §6]. -/
theorem example_median (q : ℝ) :
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      !₂[if x < q then 1 else 0, if q < x then 1 else 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
    effectiveDomain Φ S = univ ∧
      (∀ l : EuclideanSpace ℝ (Fin 2), meanSupport Φ S l =
        if 0 ≤ l 0 ∧ 0 ≤ l 1 then (((l 0 + l 1) / 2 : ℝ) : EReal) else ⊤) ∧
      meanBets Φ S = {l | 0 ≤ l 0 ∧ 0 ≤ l 1 ∧ l 0 + l 1 ≤ 2} ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x = ENNReal.ofReal
        (1 + l 0 * ((if x < q then 1 else 0) - 1 / 2) + l 1 * ((if q < x then 1 else 0) - 1 / 2))) ∧
      maximalBets Φ S = {l | l ∈ meanBets Φ S ∧ (l 0 = 0 ∨ l 1 = 0)} := by
  sorry

end Clerico2026Sequential
