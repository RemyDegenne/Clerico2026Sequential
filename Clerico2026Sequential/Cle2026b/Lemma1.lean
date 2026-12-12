/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 1: the effective domain

For a measurable statistic `Φ` and a convex set `S`, the effective domain of the null of a mean of
`Φ` in `S` (the points charged by some member) is measurable and carries every member of the null
[Cle26b, Lemma 1]. The paper's space is standard Borel; measurable singletons suffice.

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

/-- **The effective domain** [Cle26b, Lemma 1]. -/
theorem lemma_1 (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    MeasurableSet (effectiveDomain Φ S) ∧ ∀ P ∈ meanNull Φ S, P (effectiveDomain Φ S)ᶜ = 0 :=
  ⟨measurableSet_effectiveDomain hΦ hS, fun _ hP ↦ ae_iff.1 (ae_mem_effectiveDomain hΦ hS hP)⟩

end Clerico2026Sequential
