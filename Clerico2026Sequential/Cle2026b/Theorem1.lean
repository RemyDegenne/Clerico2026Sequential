/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Theorem 1: the sequential complete class

On a standard Borel space, an adapted process `E` with `E 0 ≤ 1` is an e-process for the
conditional null of a mean of `Φ` in a convex set `S` exactly when it is below, at every time and
on every path, the wealth of bets chosen measurably from the past [Cle26b, Theorem 1]. The
condition `E 0 ≤ 1` is part of the paper's definition of an e-process; LMLExplore's `IsEProcess`
gives it only when the null is nonempty.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Φ : 𝓧 → V} {S : Set V}

/-- **The complete class theorem for conditional mean constraints** [Cle26b, Theorem 1]. -/
theorem theorem_1 (hΦ : Measurable Φ) (hS : Convex ℝ S) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : Adapted Filtration.piLT E) :
    (IsEProcess E Filtration.piLT (condMeanNull Φ S) ∧ ∀ ω, E 0 ω ≤ 1) ↔
      ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
        (∀ k ω, l k ω ∈ meanBets Φ S) ∧ ∀ n ω, E n ω ≤ affineWealth Φ S l n ω := by
  sorry

end Clerico2026Sequential
