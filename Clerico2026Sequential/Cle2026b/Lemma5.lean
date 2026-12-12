/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 5: Borel selection of dominating linear functionals

Let `A`, `B` be Polish spaces, `f : A × B → ℝ` upper semi-analytic and `φ : B → V` Borel. If
`f (a, b) ≤ ⟪γ a, φ b⟫` for some map `γ`, then there is a Borel `Γ` with the same bound
[Cle26b, Lemma 5], which is [Cle26c, Corollary 3]. The paper's spaces are standard Borel, which
carry a Polish topology generating their σ-algebra.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Borel selection of dominating linear functionals** [Cle26b, Lemma 5]. -/
theorem lemma_5 {A B V : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A]
    [BorelSpace A] [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {f : A × B → ℝ} (hf : UpperSemiAnalytic f) {φ : B → V} (hφ : Measurable φ)
    {γ : A → V} (hfγ : ∀ a b, f (a, b) ≤ ⟪γ a, φ b⟫) :
    ∃ Γ : A → V, Measurable Γ ∧ ∀ a b, f (a, b) ≤ ⟪Γ a, φ b⟫ :=
  exists_measurable_le_inner_real hf hφ hfγ

end Clerico2026Sequential
