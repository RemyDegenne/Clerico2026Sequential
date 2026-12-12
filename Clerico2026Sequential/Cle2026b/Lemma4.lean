/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Lemma 4: one-step domination

If the null is nonempty and the effective domain is the whole space, then for every e-process `E`
for the conditional null there is a bet `λ` that dominates `E` at level `1`: for every member `Q`
of the conditional null, every bounded stopping time `τ` and every first observation `x`, the mean
under `Q` of the process `s ↦ E (s + 1) (x, ·)` stopped at `τ` is at most `e_λ(x)`
[Cle26b, Lemma 4].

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

/-- **One-step domination** [Cle26b, Lemma 4]. -/
theorem lemma_4 (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (hD : effectiveDomain Φ S = univ) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E Filtration.piLT (condMeanNull Φ S)) :
    ∃ l ∈ meanBets Φ S, ∀ Q ∈ condMeanNull Φ S, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime Filtration.piLT τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) → ∀ x : 𝓧,
        ∫⁻ ω, stoppedValue (fun s ω' ↦ E (s + 1) fun n ↦ if n = 0 then x else ω' (n - 1)) τ ω ∂Q ≤
          affineEVar Φ S l x := by
  sorry

end Clerico2026Sequential
