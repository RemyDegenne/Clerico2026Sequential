/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Proposition 1: the one-step complete class

A measurable `E : 𝓧 → [0, ∞]` is an e-variable for the null of a mean of `Φ` in a convex set `S`
exactly when it is below, everywhere, the affine e-variable of some bet [Cle26b, Proposition 1].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Φ : 𝓧 → V} {S : Set V}

/-- **The one-step complete class** [Cle26b, Proposition 1]. -/
theorem proposition_1 (hΦ : Measurable Φ) (hS : Convex ℝ S) {E : 𝓧 → ℝ≥0∞} (hE : Measurable E) :
    IsEVar E (meanNull Φ S) ↔ ∃ l ∈ meanBets Φ S, ∀ x, E x ≤ affineEVar Φ S l x :=
  isEVar_meanNull_iff hΦ hS hE

end Clerico2026Sequential
