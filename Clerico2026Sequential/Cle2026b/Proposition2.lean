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
# Proposition 2: the minimal complete classes

If the null is nonempty, the affine e-variables of the maximal bets form the minimal complete class
of e-variables for the null of a mean of `Φ` in `S`, and the wealths of predictable Borel bets with
maximal values form the minimal complete class of e-processes for the conditional null
[Cle26b, Proposition 2]. Minimal complete classes are LMLExplore's `IsMinimalCompleteClass` for the
pointwise order: complete classes whose members are maximal.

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

/-- **The minimal complete classes** [Cle26b, Proposition 2]. -/
theorem proposition_2 (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    IsMinimalCompleteClass ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S '' maximalBets Φ S) ∧
      IsMinimalCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ S)}
        {E | ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
          (∀ k ω, l k ω ∈ maximalBets Φ S) ∧ E = affineWealth Φ S l} :=
  ⟨isMinimalCompleteClass_affineEVar_maximalBets hΦ hS hne,
    isMinimalCompleteClass_predictableWealths hΦ hS hne⟩

end Clerico2026Sequential
