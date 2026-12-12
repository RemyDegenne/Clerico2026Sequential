/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Basic
public import LMLExplore.Order.Filter.CompleteClass
public import Statlib.EValues.EVariable
import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass
import Clerico2026Sequential.ForLMLExplore.MeasureTheory.Constructions.Polish.ClosedSelection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Convex.Extreme

/-!
# Maximal bets of the null of a mean in a convex set

The **maximal bets** `ProbabilityTheory.maximalBets Φ S` are the bets whose affine e-variable is a
maximal e-variable for the null of a mean of `Φ` in `S`: no e-variable is strictly above it
everywhere [Cle26b, §5]. Restricting predictable products of affine e-variables to maximal bets
gives the minimal complete classes of e-variables and e-processes
(`ProbabilityTheory.isMinimalCompleteClass_affineEVar_maximalBets`,
`ProbabilityTheory.isMinimalCompleteClass_predictableWealths`).

## Main definitions

* `ProbabilityTheory.maximalBets Φ S`: the maximal bets.

## Main statements

* `ProbabilityTheory.isClosed_meanBets`, `ProbabilityTheory.convex_meanBets`: the bets form a closed
  convex set.
* `ProbabilityTheory.isBounded_meanBets_inter_direction`: the bets in the direction of the affine
  span of the values of `Φ` on the effective domain form a bounded set [Cle26b, proof of Lemma 6].
* `ProbabilityTheory.mem_maximalBets_iff`: maximality among all the e-variables is maximality among
  the affine ones.
* `ProbabilityTheory.mem_maximalBets_of_forall_exists_lintegral_eq_one`: a bet is maximal when each
  point of the effective domain is charged by a member of the null under which its affine e-variable
  has mean `1`. `ProbabilityTheory.maximalBets_singleton`: every bet is maximal for an equality
  constraint [Cle26b, Corollary 1].
* `ProbabilityTheory.exists_measurable_mem_maximalBets`: the maximal bets form a Borel set, and a
  Borel map sends each bet to a maximal bet that dominates it [Cle26b, Lemma 6].

## Implementation notes

[Cle26b] fixes a point `y₀ ∈ S` in the relative interior of the convex hull of the values of `Φ` on
the effective domain, and chooses, among the bets above `λ`, one with the largest value
`1 + ⟪η, y₀⟫ - meanSupport Φ S η` at `y₀`. The same is done here, with two differences.

* The Borel choice does not use the theorem on Borel sets with σ-compact sections
  (Theorem 18.18 of [Kec95]). The conditions on `η` are linear inequalities, whose coefficients are
  continuous in `λ`, its support function and the value at `y₀`. They define a closed relation,
  which has a measurable selection by `IsClosed.exists_measurable_forall_mem`, and the parameters
  are Borel functions of `λ`.
* The relative interior is described by its directions: from `y₀` one can move inside the convex
  hull in every direction of its affine span
  (`ProbabilityTheory.exists_mem_forall_direction_add_smul_mem`). The bound on the bets then comes
  from the uniform boundedness principle, with no explicit radius.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **maximal bets** [Cle26b, §5]: the bets whose affine e-variable is a maximal e-variable
for the null of a mean of `Φ` in `S`, everywhere. -/
def maximalBets (Φ : 𝓧 → V) (S : Set V) : Set V :=
  {l | l ∈ meanBets Φ S ∧
    IsAdmissible ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S l)}

variable {Φ : 𝓧 → V} {S : Set V} {l l' : V} {x : 𝓧}

lemma maximalBets_subset_meanBets : maximalBets Φ S ⊆ meanBets Φ S := fun _ hl ↦ hl.1

lemma isAdmissible_of_mem_maximalBets (hl : l ∈ maximalBets Φ S) :
    IsAdmissible ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S l) :=
  hl.2

/-- The bets form a closed set. -/
lemma isClosed_meanBets (Φ : 𝓧 → V) (S : Set V) : IsClosed (meanBets Φ S) := by
  have h : meanBets Φ S = ⋂ x ∈ effectiveDomain Φ S,
      ⋂ y ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V),
        {l | ⟪l, y⟫ ≤ 1 + ⟪l, Φ x⟫} := by
    ext l
    simp only [mem_meanBets, meanSupport_def, iSup₂_le_iff, EReal.coe_le_coe_iff, mem_iInter,
      mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
    isClosed_le (by fun_prop) (by fun_prop)

/-- The bets form a convex set. -/
lemma convex_meanBets (Φ : 𝓧 → V) (S : Set V) : Convex ℝ (meanBets Φ S) := by
  intro l hl l' hl' a b ha hb hab x hx
  refine meanSupport_le fun y hyS hyA ↦ EReal.coe_le_coe_iff.2 ?_
  have h := EReal.coe_le_coe_iff.1 ((le_meanSupport (l := l) hyS hyA).trans (hl x hx))
  have h' := EReal.coe_le_coe_iff.1 ((le_meanSupport (l := l') hyS hyA).trans (hl' x hx))
  simp only [inner_add_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]

/-- A lower bound of `⟪v, Φ x⟫` on the effective domain holds on the convex hull of the values of
`Φ` there. -/
private lemma le_inner_of_mem_convexHull {v z : V} {c : ℝ}
    (h : ∀ x ∈ effectiveDomain Φ S, c ≤ ⟪v, Φ x⟫)
    (hz : z ∈ convexHull ℝ (Φ '' effectiveDomain Φ S)) : c ≤ ⟪v, z⟫ := by
  have hconv : Convex ℝ {z : V | c ≤ ⟪v, z⟫} := convex_halfSpace_ge (innerₛₗ ℝ v).isLinear _
  exact convexHull_min (t := {z : V | c ≤ ⟪v, z⟫}) (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx) hconv hz

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V]

/-- If the null is nonempty, some point `y₀ ∈ S` lies in the convex hull `C` of the values of `Φ` on
the effective domain, and one can move from `y₀` inside `C` in every direction of the affine span of
these values: `y₀` is in the relative interior of `C`. -/
lemma exists_mem_forall_direction_add_smul_mem (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    ∃ y₀ ∈ S, y₀ ∈ convexHull ℝ (Φ '' effectiveDomain Φ S) ∧
      ∀ v ∈ (affineSpan ℝ (Φ '' effectiveDomain Φ S)).direction,
        ∃ ε : ℝ, 0 < ε ∧ y₀ + ε • v ∈ convexHull ℝ (Φ '' effectiveDomain Φ S) := by
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨y₀, hy₀S, hy₀C, -, heq⟩ :=
    exists_effectiveDomain_eq hS ⟨_, integral_mem_convexHull_inter hμ⟩
  have hC := convex_convexHull ℝ (range Φ)
  set D := effectiveDomain Φ S
  set Fd := hC.faceDirection hy₀C with hFd_def
  -- the points of the convex hull of the range in a face direction are in the smaller hull
  have hFC : ∀ y ∈ convexHull ℝ (range Φ), y - y₀ ∈ Fd → y ∈ convexHull ℝ (Φ '' D) := by
    intro y hyC hyF
    have hF := hC.isExtreme_setOf_sub_mem_faceDirection hy₀C
    refine convexHull_mono ?_ (hF.convexHull_inter_subset subset_rfl ⟨hyC, hyC, hyF⟩)
    rintro _ ⟨⟨x, rfl⟩, -, hx⟩
    exact ⟨x, heq ▸ hx, rfl⟩
  have hdir : (affineSpan ℝ (Φ '' D)).direction ≤ Fd := by
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
    rw [heq] at hx hx'
    simpa using Fd.sub_mem hx hx'
  refine ⟨y₀, hy₀S, hFC y₀ hy₀C (by simp), fun v hv ↦ ?_⟩
  obtain ⟨ε, hε, hv₁, -⟩ := (hC.mem_faceDirection hy₀C).1 (hdir hv)
  exact ⟨ε, hε, hFC _ hv₁ (by simpa using Fd.smul_mem ε (hdir hv))⟩

/-- If the null is nonempty, the bets in the direction of the affine span of the values of `Φ` on
the effective domain form a bounded set [Cle26b, proof of Lemma 6]: from a point `y₀ ∈ S` in the
relative interior of the convex hull `C` of these values, `1 + ⟪λ, z - y₀⟫ ≥ 0` for every `z ∈ C`.
-/
lemma isBounded_meanBets_inter_direction (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    Bornology.IsBounded
      (meanBets Φ S ∩ ((affineSpan ℝ (Φ '' effectiveDomain Φ S)).direction : Set V)) := by
  obtain ⟨y₀, hy₀S, hy₀C, hcore⟩ := exists_mem_forall_direction_add_smul_mem hS hne
  set D := effectiveDomain Φ S
  set W := (affineSpan ℝ (Φ '' D)).direction
  have hy₀A : y₀ ∈ affineSpan ℝ (Φ '' D) := convexHull_subset_affineSpan _ hy₀C
  -- every bet is at least `-1` on `C - y₀`
  have hbet : ∀ l ∈ meanBets Φ S, ∀ z ∈ convexHull ℝ (Φ '' D), ⟪l, y₀⟫ ≤ 1 + ⟪l, z⟫ := by
    intro l hl z hz
    have := le_inner_of_mem_convexHull (v := l) (c := ⟪l, y₀⟫ - 1) (fun x hx ↦ by
      have := EReal.coe_le_coe_iff.1 ((le_meanSupport (l := l) hy₀S hy₀A).trans (hl x hx))
      linarith) hz
    linarith
  have hpt : ∀ v : W, ∃ c, ∀ l : ↥(meanBets Φ S ∩ (W : Set V)),
      ‖((innerSL ℝ (l : V)).comp W.subtypeL) v‖ ≤ c := by
    intro v
    obtain ⟨ε, hε, h₁⟩ := hcore v v.property
    obtain ⟨δ, hδ, h₂⟩ := hcore (-v) (W.neg_mem v.property)
    refine ⟨max ε⁻¹ δ⁻¹, fun ⟨l, hl, _⟩ ↦ ?_⟩
    have h₁ := hbet l hl _ h₁
    have h₂ := hbet l hl _ h₂
    simp only [inner_add_right, real_inner_smul_right, inner_neg_right] at h₁ h₂
    have h₁ : -⟪l, (v : V)⟫ ≤ ε⁻¹ := by
      rw [← one_div, le_div_iff₀ hε]
      linarith
    have h₂ : ⟪l, (v : V)⟫ ≤ δ⁻¹ := by
      rw [← one_div, le_div_iff₀ hδ]
      linarith
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
      Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left ε⁻¹ δ⁻¹], h₂.trans (le_max_right _ _)⟩
  obtain ⟨c, hc⟩ := banach_steinhaus hpt
  refine isBounded_iff_forall_norm_le.2 ⟨c, fun l hl ↦ ?_⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hc ⟨0, hl⟩)
  have h := (((innerSL ℝ l).comp W.subtypeL).le_opNorm ⟨l, hl.2⟩).trans
    (mul_le_mul_of_nonneg_right (hc ⟨l, hl⟩) (norm_nonneg _))
  have hnorm : ‖(⟨l, hl.2⟩ : W)‖ = ‖l‖ := rfl
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_mul_norm, norm_mul, norm_norm, hnorm] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hl0)

/-- If the null is nonempty, the support function is finite at the bets. -/
lemma coe_toReal_meanSupport (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (hl : l ∈ meanBets Φ S) : ((meanSupport Φ S l).toReal : EReal) = meanSupport Φ S l := by
  obtain ⟨y₀, hy₀S, hy₀C, -⟩ := exists_mem_forall_direction_add_smul_mem hS hne
  obtain ⟨_, x, hx, rfl⟩ := convexHull_nonempty_iff.1 ⟨y₀, hy₀C⟩
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hl x hx))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_meanSupport hy₀S (convexHull_subset_affineSpan _ hy₀C)))

/-- If the null is nonempty, the affine e-variable of a bet is the affine function
`1 + ⟪λ, Φ x⟫ - meanSupport Φ S λ` on the effective domain, with a finite support function. -/
lemma affineEVar_eq_ofReal (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (hl : l ∈ meanBets Φ S) (hx : x ∈ effectiveDomain Φ S) :
    affineEVar Φ S l x = ENNReal.ofReal (1 + ⟪l, Φ x⟫ - (meanSupport Φ S l).toReal) := by
  rw [affineEVar_of_mem hx, ← coe_toReal_meanSupport hS hne hl, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, EReal.toReal_coe]

/-- If the null is nonempty, the affine e-variable of a bet is below that of another one exactly
when the affine functions that define them are ordered on the effective domain. -/
lemma affineEVar_le_affineEVar_iff (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (hl : l ∈ meanBets Φ S) (hl' : l' ∈ meanBets Φ S) :
    affineEVar Φ S l ≤ affineEVar Φ S l' ↔ ∀ x ∈ effectiveDomain Φ S,
      ⟪l, Φ x⟫ - (meanSupport Φ S l).toReal ≤ ⟪l', Φ x⟫ - (meanSupport Φ S l').toReal := by
  have hpos : ∀ x ∈ effectiveDomain Φ S, 0 ≤ 1 + ⟪l', Φ x⟫ - (meanSupport Φ S l').toReal := by
    intro x hx
    have h := hl' x hx
    rw [← coe_toReal_meanSupport hS hne hl', EReal.coe_le_coe_iff] at h
    linarith
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have h := h x
    rw [affineEVar_eq_ofReal hS hne hl hx, affineEVar_eq_ofReal hS hne hl' hx,
      ENNReal.ofReal_le_ofReal_iff (hpos x hx)] at h
    linarith
  · by_cases hx : x ∈ effectiveDomain Φ S
    · rw [affineEVar_eq_ofReal hS hne hl hx, affineEVar_eq_ofReal hS hne hl' hx]
      exact ENNReal.ofReal_le_ofReal (by linarith [h x hx])
    · rw [affineEVar_of_notMem hx, affineEVar_of_notMem hx]

/-- Let `y₀` be in the relative interior of the convex hull of the values of `Φ` on the effective
domain. If the affine e-variable of `l'` is above that of `l`, but is not larger at the mean `y₀`,
the two are equal: a nonnegative affine function that vanishes at a point of the relative interior
is zero. -/
private lemma affineEVar_le_of_le_of_gap_le (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    {y₀ : V} (hy₀C : y₀ ∈ convexHull ℝ (Φ '' effectiveDomain Φ S))
    (hcore : ∀ v ∈ (affineSpan ℝ (Φ '' effectiveDomain Φ S)).direction,
      ∃ ε : ℝ, 0 < ε ∧ y₀ + ε • v ∈ convexHull ℝ (Φ '' effectiveDomain Φ S))
    (hl : l ∈ meanBets Φ S) (hl' : l' ∈ meanBets Φ S)
    (hle : affineEVar Φ S l ≤ affineEVar Φ S l')
    (hgap : ⟪l', y₀⟫ - (meanSupport Φ S l').toReal ≤ ⟪l, y₀⟫ - (meanSupport Φ S l).toReal) :
    affineEVar Φ S l' ≤ affineEVar Φ S l := by
  rw [affineEVar_le_affineEVar_iff hS hne hl hl'] at hle
  rw [affineEVar_le_affineEVar_iff hS hne hl' hl]
  intro x hx
  have hxA : Φ x ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) :=
    subset_affineSpan ℝ _ (mem_image_of_mem Φ hx)
  obtain ⟨ε, hε, hz⟩ := hcore (y₀ - Φ x)
    (AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy₀C) hxA)
  have h := le_inner_of_mem_convexHull (v := l' - l)
    (c := (meanSupport Φ S l').toReal - (meanSupport Φ S l).toReal) (fun x' hx' ↦ by
      rw [inner_sub_left]
      linarith [hle x' hx']) hz
  simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_right] at h
  nlinarith [mul_nonneg hε.le (sub_nonneg.2 hgap)]

section Measurable

variable [MeasurableSpace V] [BorelSpace V]

/-- Maximality of an affine e-variable among all the e-variables is maximality among the affine
ones, by [Cle26b, Proposition 1]. -/
lemma mem_maximalBets_iff (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    l ∈ maximalBets Φ S ↔ l ∈ meanBets Φ S ∧ ∀ l' ∈ meanBets Φ S,
      affineEVar Φ S l ≤ affineEVar Φ S l' → affineEVar Φ S l' ≤ affineEVar Φ S l := by
  refine ⟨fun hl ↦ ⟨hl.1, fun l' hl' hle ↦ ?_⟩, fun ⟨hl, h⟩ ↦
    ⟨hl, isAdmissible_top_iff.2 ⟨isEVar_affineEVar hΦ hS hl, fun E hE hle ↦ ?_⟩⟩⟩
  · exact (isAdmissible_top_iff.1 hl.2).2 (isEVar_affineEVar hΦ hS hl') hle
  · obtain ⟨l', hl', hEl'⟩ := (isEVar_meanNull_iff hΦ hS hE.measurable).1 hE
    exact le_trans (b := affineEVar Φ S l') hEl' (h l' hl' (hle.trans hEl'))

/-- A bet is maximal as soon as each point of the effective domain is charged by a member of the
null under which its affine e-variable has mean `1`. -/
lemma mem_maximalBets_of_forall_exists_lintegral_eq_one (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : l ∈ meanBets Φ S) (h : ∀ x ∈ effectiveDomain Φ S, ∃ μ ∈ meanNull Φ S, μ {x} ≠ 0 ∧
      ∫⁻ x, affineEVar Φ S l x ∂μ = 1) : l ∈ maximalBets Φ S := by
  refine ⟨hl, isAdmissible_top_iff.2 ⟨isEVar_affineEVar hΦ hS hl, fun E hE hle x ↦ ?_⟩⟩
  by_cases hx : x ∈ effectiveDomain Φ S
  swap
  · rw [affineEVar_of_notMem hx]
    exact le_top
  obtain ⟨μ, hμ, hμx, hμ1⟩ := h x hx
  have hae : affineEVar Φ S l =ᵐ[μ] E :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) (by simp [hμ1]) hE.measurable.aemeasurable
      ((hE.lintegral_le_one hμ).trans hμ1.ge)
  by_contra hne
  exact hμx (measure_mono_null (singleton_subset_iff.2 fun h ↦ hne h.ge) (ae_iff.1 hae))

/-- For an equality constraint with a nonempty null, every bet is maximal [Cle26b, Corollary 1]:
the affine e-variables have mean `1` under every member of the null. -/
lemma maximalBets_singleton (hΦ : Measurable Φ) {m : V} (hne : (meanNull Φ {m}).Nonempty) :
    maximalBets Φ {m} = meanBets Φ {m} :=
  maximalBets_subset_meanBets.antisymm fun _ hl ↦
    mem_maximalBets_of_forall_exists_lintegral_eq_one hΦ (convex_singleton m) hl
      fun _ ⟨μ, hμ, hx⟩ ↦
        ⟨μ, hμ, hx, (isExactEVar_affineEVar_singleton hΦ hne hl).lintegral_eq_one hμ⟩

end Measurable

section Selection

/-- The relation from which the maximal bets are selected. Between the parameters `(c, λ, a)` and
the vector `η` it holds, for `λ` a bet and `c` its support function, exactly when `η` is a bet whose
affine e-variable is above that of `λ` and has the value `a` or more at the mean `y₀`. -/
private def domRel (Φ : 𝓧 → V) (S : Set V) (y₀ : V) : Set ((ℝ × V × ℝ) × V) :=
  {p | ∀ s ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V),
    (∀ x ∈ effectiveDomain Φ S, ⟪p.2, s⟫ ≤ p.1.1 + ⟪p.2, Φ x⟫ - ⟪p.1.2.1, Φ x⟫) ∧
      ⟪p.2, s⟫ ≤ 1 + ⟪p.2, y₀⟫ - p.1.2.2}

omit [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V] in
private lemma isClosed_domRel (Φ : 𝓧 → V) (S : Set V) (y₀ : V) : IsClosed (domRel Φ S y₀) := by
  have h : domRel Φ S y₀ = ⋂ s ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V),
      (⋂ x ∈ effectiveDomain Φ S,
        {p : (ℝ × V × ℝ) × V | ⟪p.2, s⟫ ≤ p.1.1 + ⟪p.2, Φ x⟫ - ⟪p.1.2.1, Φ x⟫}) ∩
      {p | ⟪p.2, s⟫ ≤ 1 + ⟪p.2, y₀⟫ - p.1.2.2} := by
    ext p
    simp only [domRel, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun s _ ↦ (isClosed_biInter fun x _ ↦
    isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private lemma mem_domRel_iff (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) {y₀ : V}
    (hl : l ∈ meanBets Φ S) {a : ℝ} {η : V} :
    (((meanSupport Φ S l).toReal, l, a), η) ∈ domRel Φ S y₀ ↔ η ∈ meanBets Φ S ∧
      affineEVar Φ S l ≤ affineEVar Φ S η ∧
        a ≤ 1 + ⟪η, y₀⟫ - (meanSupport Φ S η).toReal := by
  obtain ⟨y₁, hy₁S, hy₁C, -⟩ := exists_mem_forall_direction_add_smul_mem hS hne
  have hy₁ : y₁ ∈ S ∩ (affineSpan ℝ (Φ '' effectiveDomain Φ S) : Set V) :=
    ⟨hy₁S, convexHull_subset_affineSpan _ hy₁C⟩
  constructor
  · intro h
    have h₁ : ∀ x ∈ effectiveDomain Φ S, meanSupport Φ S η ≤
        (((meanSupport Φ S l).toReal + ⟪η, Φ x⟫ - ⟪l, Φ x⟫ : ℝ) : EReal) := fun x hx ↦
      meanSupport_le fun s hsS hsA ↦ EReal.coe_le_coe_iff.2 ((h s ⟨hsS, hsA⟩).1 x hx)
    have h₂ : meanSupport Φ S η ≤ ((1 + ⟪η, y₀⟫ - a : ℝ) : EReal) :=
      meanSupport_le fun s hsS hsA ↦ EReal.coe_le_coe_iff.2 (h s ⟨hsS, hsA⟩).2
    have hη : η ∈ meanBets Φ S := fun x hx ↦ (h₁ x hx).trans <| EReal.coe_le_coe_iff.2 <| by
      have := hl x hx
      rw [← coe_toReal_meanSupport hS hne hl, EReal.coe_le_coe_iff] at this
      linarith
    rw [← coe_toReal_meanSupport hS hne hη, EReal.coe_le_coe_iff] at h₂
    refine ⟨hη, (affineEVar_le_affineEVar_iff hS hne hl hη).2 fun x hx ↦ ?_, by linarith⟩
    have := h₁ x hx
    rw [← coe_toReal_meanSupport hS hne hη, EReal.coe_le_coe_iff] at this
    linarith
  · rintro ⟨hη, hle, ha⟩ s ⟨hsS, hsA⟩
    have hs := le_meanSupport (l := η) hsS hsA
    rw [← coe_toReal_meanSupport hS hne hη, EReal.coe_le_coe_iff] at hs
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have := (affineEVar_le_affineEVar_iff hS hne hl hη).1 hle x hx
      dsimp only
      linarith
    · dsimp only
      linarith

/-- Among the bets whose affine e-variable is above that of `l`, one has the largest value at
`y₀`. -/
private lemma exists_max_domRel (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) {y₀ : V}
    (hy₀S : y₀ ∈ S) (hy₀C : y₀ ∈ convexHull ℝ (Φ '' effectiveDomain Φ S))
    (hl : l ∈ meanBets Φ S) : ∃ a : ℝ, ∃ η,
      (((meanSupport Φ S l).toReal, l, a), η) ∈ domRel Φ S y₀ ∧
        ∀ a' η', (((meanSupport Φ S l).toReal, l, a'), η') ∈ domRel Φ S y₀ → a' ≤ a := by
  set D := effectiveDomain Φ S
  set A := affineSpan ℝ (Φ '' D) with hA_def
  set c := (meanSupport Φ S l).toReal
  have hy₀A : y₀ ∈ A := convexHull_subset_affineSpan _ hy₀C
  -- projecting `η` on the direction of `A` changes nothing
  have hproj : ∀ a η, ((c, l, a), η) ∈ domRel Φ S y₀ →
      ((c, l, a), A.direction.starProjection η) ∈ domRel Φ S y₀ := by
    intro a η h s hs
    have hin : ∀ v ∈ A.direction, ⟪A.direction.starProjection η, v⟫ = ⟪η, v⟫ := fun v hv ↦ by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hv]
    obtain ⟨h₁, h₂⟩ := h s hs
    have h0 := hin _ (AffineSubspace.vsub_mem_direction hs.2 hy₀A)
    simp only [vsub_eq_sub, inner_sub_right] at h0
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx0 := hin _ (AffineSubspace.vsub_mem_direction hs.2
        (subset_affineSpan ℝ _ (mem_image_of_mem Φ hx)))
      simp only [vsub_eq_sub, inner_sub_right] at hx0
      have := h₁ x hx
      dsimp only at this ⊢
      linarith
    · dsimp only at h₂ ⊢
      linarith
  -- the values at `y₀` are at most `1`
  have hle1 : ∀ a η, ((c, l, a), η) ∈ domRel Φ S y₀ → a ≤ 1 := fun a η h ↦ by
    have := (h y₀ ⟨hy₀S, hy₀A⟩).2
    dsimp only at this
    linarith
  set a₀ := 1 + ⟪l, y₀⟫ - (meanSupport Φ S l).toReal with ha₀_def
  have ha₀ : ((c, l, a₀), l) ∈ domRel Φ S y₀ :=
    (mem_domRel_iff hS hne hl).2 ⟨hl, le_rfl, le_rfl⟩
  let K : Set (ℝ × V) := {p | ((c, l, p.1), p.2) ∈ domRel Φ S y₀ ∧ p.2 ∈ A.direction ∧ a₀ ≤ p.1}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK : K = (fun p : ℝ × V ↦ ((c, l, p.1), p.2)) ⁻¹' domRel Φ S y₀ ∩
          ({p | p.2 ∈ A.direction} ∩ {p | a₀ ≤ p.1}) := by
        ext p
        simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      rw [hK]
      refine ((isClosed_domRel Φ S y₀).preimage (by fun_prop)).inter (IsClosed.inter ?_ ?_)
      · exact (Submodule.isClosed_of_finiteDimensional A.direction).preimage continuous_snd
      · exact isClosed_le continuous_const continuous_fst
    · refine ((Metric.isBounded_Icc a₀ 1).prod
        (isBounded_meanBets_inter_direction hS hne)).subset ?_
      rintro ⟨a, η⟩ ⟨h, hη, ha⟩
      exact ⟨⟨ha, hle1 a η h⟩, ((mem_domRel_iff hS hne hl).1 h).1, hη⟩
  obtain ⟨⟨a, η⟩, ⟨hη, -, ha⟩, hmax⟩ := hKc.exists_isMaxOn
    ⟨(a₀, _), hproj _ _ ha₀, Submodule.starProjection_apply_mem _ _, le_rfl⟩
    continuous_fst.continuousOn
  refine ⟨a, η, hη, fun a' η' h ↦ ?_⟩
  by_cases ha' : a₀ ≤ a'
  · exact hmax (a := (a', A.direction.starProjection η'))
      ⟨hproj _ _ h, Submodule.starProjection_apply_mem _ _, ha'⟩
  · exact (not_le.1 ha').le.trans ha

variable [MeasurableSpace V] [BorelSpace V]

/-- **Maximal bets** [Cle26b, Lemma 6]: if the null of a mean in a convex set `S` is nonempty, the
maximal bets form a Borel set, and a Borel map sends each bet to a maximal bet whose affine
e-variable is above its own, and each maximal bet to itself. -/
lemma exists_measurable_mem_maximalBets (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) :
    MeasurableSet (maximalBets Φ S) ∧ ∃ J : V → V, Measurable J ∧
      (∀ l ∈ meanBets Φ S, J l ∈ maximalBets Φ S ∧ affineEVar Φ S l ≤ affineEVar Φ S (J l)) ∧
      ∀ l ∈ maximalBets Φ S, J l = l := by
  classical
  obtain ⟨y₀, hy₀S, hy₀C, hcore⟩ := exists_mem_forall_direction_add_smul_mem hS hne
  set R := domRel Φ S y₀
  have hR : IsClosed R := isClosed_domRel Φ S y₀
  set c : V → ℝ := fun l ↦ (meanSupport Φ S l).toReal with hc_def
  have hc : Measurable c := (measurable_meanSupport Φ S).ereal_toReal
  have hΛ : MeasurableSet (meanBets Φ S) := (isClosed_meanBets Φ S).measurableSet
  -- the largest value `j l` at `y₀` of a bet above `l`, and its measurability
  choose! j η hη hmax using fun l (hl : l ∈ meanBets Φ S) ↦
    exists_max_domRel hS hne hy₀S hy₀C hl
  have hj : Measurable (indicator (meanBets Φ S) j) := by
    refine measurable_of_Ici fun a ↦ ?_
    have hset : indicator (meanBets Φ S) j ⁻¹' Ici a =
        (meanBets Φ S ∩ {l | ∃ η, ((c l, l, a), η) ∈ R}) ∪ ((meanBets Φ S)ᶜ ∩ {_l | a ≤ 0}) := by
      ext l
      by_cases hl : l ∈ meanBets Φ S
      · simp only [mem_preimage, indicator_of_mem hl, mem_Ici, mem_union, mem_inter_iff, hl,
          mem_compl_iff, not_true_eq_false, false_and, or_false, true_and, mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨η l, ?_⟩, fun ⟨η', h⟩ ↦ hmax l hl a η' h⟩
        obtain ⟨h₁, h₂, h₃⟩ := (mem_domRel_iff hS hne hl).1 (hη l hl)
        exact (mem_domRel_iff hS hne hl).2 ⟨h₁, h₂, h.trans h₃⟩
      · simp [hl]
    rw [hset]
    refine (hΛ.inter ?_).union (hΛ.compl.inter (MeasurableSet.const _))
    exact hR.measurableSet_setOf_exists.preimage
      (hc.prodMk (measurable_id.prodMk measurable_const))
  -- a Borel choice of the bet that has this value
  obtain ⟨f, hf, hfR⟩ := hR.exists_measurable_forall_mem
  set J₀ : V → V := fun l ↦ f (c l, l, indicator (meanBets Φ S) j l) with hJ₀_def
  have hJ₀ : Measurable J₀ := hf.comp (hc.prodMk (measurable_id.prodMk hj))
  have hJ₀R : ∀ l ∈ meanBets Φ S, ((c l, l, j l), J₀ l) ∈ R := fun l hl ↦ by
    simp only [hJ₀_def, indicator_of_mem hl]
    exact hfR _ _ (hη l hl)
  -- a bet above `l` with the largest value at `y₀` is maximal
  have key : ∀ l ∈ meanBets Φ S, ∀ η ∈ meanBets Φ S, affineEVar Φ S l ≤ affineEVar Φ S η →
      j l ≤ 1 + ⟪η, y₀⟫ - c η → η ∈ maximalBets Φ S := by
    intro l hl η hη hle hjη
    refine (mem_maximalBets_iff hΦ hS).2 ⟨hη, fun l' hl' hle' ↦ ?_⟩
    have := hmax l hl _ l' ((mem_domRel_iff hS hne hl).2 ⟨hl', hle.trans hle', le_rfl⟩)
    exact affineEVar_le_of_le_of_gap_le hS hne hy₀C hcore hη hl' hle' (by linarith)
  have hJ₀max : ∀ l ∈ meanBets Φ S, J₀ l ∈ maximalBets Φ S ∧
      affineEVar Φ S l ≤ affineEVar Φ S (J₀ l) := fun l hl ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := (mem_domRel_iff hS hne hl).1 (hJ₀R l hl)
    exact ⟨key l hl _ h₁ h₂ h₃, h₂⟩
  -- the maximal bets are those with the largest value at `y₀` among the bets above them
  have hset : maximalBets Φ S =
      meanBets Φ S ∩ {l | indicator (meanBets Φ S) j l ≤ 1 + ⟪l, y₀⟫ - c l} := by
    ext l
    refine ⟨fun hl ↦ ⟨hl.1, ?_⟩, fun ⟨hl, h⟩ ↦ ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := (mem_domRel_iff hS hne hl.1).1 (hJ₀R l hl.1)
      have h := ((mem_maximalBets_iff hΦ hS).1 hl).2 _ h₁ h₂
      rw [mem_ofPred_eq, indicator_of_mem hl.1]
      rw [affineEVar_le_affineEVar_iff hS hne h₁ hl.1] at h
      have h := le_inner_of_mem_convexHull (v := l - J₀ l) (c := c l - c (J₀ l)) (fun x hx ↦ by
        rw [inner_sub_left]
        linarith [h x hx]) hy₀C
      rw [inner_sub_left] at h
      linarith
    · rw [mem_ofPred_eq, indicator_of_mem hl] at h
      exact key l hl l hl le_rfl h
  have hmeas : MeasurableSet (maximalBets Φ S) := by
    rw [hset]
    exact hΛ.inter (measurableSet_le hj
      ((measurable_const.add (measurable_id.inner_const (c := y₀))).sub hc))
  refine ⟨hmeas, fun l ↦ if l ∈ maximalBets Φ S then l else J₀ l,
    Measurable.ite hmeas measurable_id hJ₀, fun l hl ↦ ?_, fun l hl ↦ by simp [hl]⟩
  dsimp only
  split_ifs with h
  exacts [⟨h, le_rfl⟩, hJ₀max l hl]

/-- If the null is nonempty, the maximal bets form a Borel set [Cle26b, Lemma 6]. -/
lemma measurableSet_maximalBets (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) : MeasurableSet (maximalBets Φ S) :=
  (exists_measurable_mem_maximalBets hΦ hS hne).1

end Selection

end ProbabilityTheory
