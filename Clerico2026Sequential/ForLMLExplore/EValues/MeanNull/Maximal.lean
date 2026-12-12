/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Basic
public import LMLExplore.Order.Filter.CompleteClass
public import Statlib.EValues.EVariable

/-!
# Maximal bets of the null of a mean in a convex set

The **maximal bets** `ProbabilityTheory.maximalBets Φ S` are the bets whose affine e-variable is a
maximal e-variable for the null of a mean of `Φ` in `S`: no e-variable is strictly above it
everywhere [Cle26b, §5]. Restricting predictable products of affine e-variables to maximal bets
gives the minimal complete classes of e-variables and e-processes [Cle26b, Proposition 2].

## Main definitions

* `ProbabilityTheory.maximalBets Φ S`: the maximal bets.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **maximal bets** [Cle26b, §5]: the bets whose affine e-variable is a maximal e-variable
for the null of a mean of `Φ` in `S`, everywhere. -/
def maximalBets (Φ : 𝓧 → V) (S : Set V) : Set V :=
  {l | l ∈ meanBets Φ S ∧
    IsAdmissible ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S l)}

end ProbabilityTheory
