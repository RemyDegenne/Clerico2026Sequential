/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 6: maximal bets

If the null is nonempty, the maximal bets form a Borel set, and there is a Borel map `J` sending
every bet to a maximal bet whose affine e-variable is at least the original one, and fixing the
maximal bets [Cle26b, Lemma 6]. The paper's `J` is defined on the bets; here it is a Borel map on
`V` with these properties on the bets.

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

/-- **Maximal bets** [Cle26b, Lemma 6]. -/
theorem lemma_6 (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    MeasurableSet (maximalBets Φ S) ∧ ∃ J : V → V, Measurable J ∧
      (∀ l ∈ meanBets Φ S, J l ∈ maximalBets Φ S ∧
        ∀ x, affineEVar Φ S l x ≤ affineEVar Φ S (J l) x) ∧
      ∀ l ∈ maximalBets Φ S, J l = l :=
  exists_measurable_mem_maximalBets hΦ hS hne

end Clerico2026Sequential
