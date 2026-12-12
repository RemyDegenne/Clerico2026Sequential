/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass
import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.MinimalCompleteClass

/-!
# Corollary 1: equality constraints

For an equality constraint `S = {m}` with a nonempty null, every bet is maximal, and the wealths of
predictable Borel bets already form the minimal complete class of e-processes
[Cle26b, Corollary 1].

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

/-- **Equality constraints** [Cle26b, Corollary 1]. -/
theorem corollary_1 (hΦ : Measurable Φ) {m : V} (hne : (meanNull Φ {m}).Nonempty) :
    maximalBets Φ {m} = meanBets Φ {m} ∧
      IsMinimalCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ {m})}
        {E | ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
          (∀ k ω, l k ω ∈ meanBets Φ {m}) ∧ E = affineWealth Φ {m} l} :=
  ⟨maximalBets_singleton hΦ hne, isMinimalCompleteClass_predictableWealths_singleton hΦ hne⟩

end Clerico2026Sequential
