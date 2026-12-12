/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 2: affine e-variables

The affine e-variable `1 + ⟪λ, Φ x⟫ - σ(λ)` of a bet, infinite off the effective domain, is an
e-variable for the null of a mean of `Φ` in `S` [Cle26b, Lemma 2].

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

/-- **Affine e-variables are e-variables** [Cle26b, Lemma 2]. -/
theorem lemma_2 (hΦ : Measurable Φ) (hS : Convex ℝ S) {l : V} (hl : l ∈ meanBets Φ S) :
    IsEVar (affineEVar Φ S l) (meanNull Φ S) :=
  isEVar_affineEVar hΦ hS hl

end Clerico2026Sequential
