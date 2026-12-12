/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 3: predictable affine products are e-processes

On a standard Borel space, the wealth of bets chosen measurably from the past is an e-process for
the conditional null of a mean of `Φ` in `S` [Cle26b, Lemma 3].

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

/-- **Predictable affine products are e-processes** [Cle26b, Lemma 3]. -/
theorem lemma_3 (hΦ : Measurable Φ) (hS : Convex ℝ S) {l : ℕ → (ℕ → 𝓧) → V}
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsEProcess (affineWealth Φ S l) Filtration.piLT (condMeanNull Φ S) :=
  isEProcess_affineWealth hΦ hS hl hlm

end Clerico2026Sequential
