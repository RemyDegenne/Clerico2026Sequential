/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# Bets whose support function is attained

Let `ProbabilityTheory.meanNull Φ S` be the null of a mean of a statistic `Φ : 𝓧 → V` in a set
`S`. When the linear functional `⟪λ, ·⟫` has a maximum on `S` at a mean `y` of `Φ`, the support
function `ProbabilityTheory.meanSupport Φ S λ` is `⟪λ, y⟫`, and the affine e-variable of the bet `λ`
has expectation `1` under every law of mean `y`. If these laws charge every point of the effective
domain, the bet is maximal. For an equality constraint `S = {y}` this says that every bet is
maximal, as in Corollary 1 of [Cle26b]; the examples of §6 of [Cle26b], with inequality constraints,
are other cases.

## Main statements

For a measurable `Φ` with values in a finite-dimensional space, on a measurable space with
measurable singletons:

* `ProbabilityTheory.meanSupport_eq_inner`: if `y ∈ S` is in the convex hull of the range of `Φ` and
  maximizes `⟪λ, ·⟫` on `S`, the support function at `λ` is `⟪λ, y⟫`.
* `ProbabilityTheory.mem_maximalBets_of_meanSupport_eq_inner`: for a convex `S`, a bet `λ` with
  `meanSupport Φ S λ = ⟪λ, y⟫`, for a `y ∈ S` such that the laws of mean `y` charge every point of
  the effective domain, is maximal.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Φ : 𝓧 → V} {S T : Set V} {l y : V} {x : 𝓧} {c : ℝ}

/-- The effective domain of the null of a mean in a set grows with the set. -/
@[gcongr]
lemma effectiveDomain_mono (hST : S ⊆ T) : effectiveDomain Φ S ⊆ effectiveDomain Φ T :=
  fun _ ⟨μ, hμ, hx⟩ ↦ ⟨μ, meanNull_mono hST hμ, hx⟩

/-- If the laws of mean `y`, for some `y ∈ S`, charge every point, the effective domain of the null
of a mean in `S` is the whole space. -/
lemma effectiveDomain_eq_univ_of_mem (hy : y ∈ S) (h : effectiveDomain Φ {y} = univ) :
    effectiveDomain Φ S = univ :=
  eq_univ_of_univ_subset (h ▸ effectiveDomain_mono (singleton_subset_iff.2 hy))

/-- On the effective domain, the affine e-variable of `λ` is `1 + ⟪λ, Φ x⟫ - c` when the support
function at `λ` is the real number `c`. -/
lemma affineEVar_of_meanSupport_eq (hx : x ∈ effectiveDomain Φ S)
    (h : meanSupport Φ S l = (c : EReal)) :
    affineEVar Φ S l x = ENNReal.ofReal (1 + ⟪l, Φ x⟫ - c) := by
  rw [affineEVar_of_mem hx, h, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- When the support function at `λ` is the real number `c`, `λ` is a bet exactly when
`c ≤ 1 + ⟪λ, Φ x⟫` at every point `x` of the effective domain. -/
lemma mem_meanBets_iff_of_meanSupport_eq (h : meanSupport Φ S l = (c : EReal)) :
    l ∈ meanBets Φ S ↔ ∀ x ∈ effectiveDomain Φ S, c ≤ 1 + ⟪l, Φ x⟫ := by
  simp only [mem_meanBets, h, EReal.coe_le_coe_iff]

variable [MeasurableSingletonClass 𝓧] [FiniteDimensional ℝ V]

/-- If a point of `S` is a combination, with positive weights, of `Φ x` and of a point of the convex
hull of the range of `Φ`, then `x` is in the effective domain. -/
lemma mem_effectiveDomain_of_combination_mem {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) {z : V}
    (hz : z ∈ convexHull ℝ (range Φ)) (h : a • Φ x + (1 - a) • z ∈ S) :
    x ∈ effectiveDomain Φ S := by
  have h1 : 0 < 1 - a := by linarith
  refine mem_effectiveDomain_iff.2 ⟨_, h, a / (1 - a), div_pos ha h1, ?_⟩
  convert hz using 1
  match_scalars <;> field_simp <;> ring

variable [MeasurableSpace V] [BorelSpace V]

/-- A point of `S` in the convex hull of the range of a measurable `Φ` is in the affine span of the
values of `Φ` on the effective domain. -/
lemma mem_affineSpan_effectiveDomain (hΦ : Measurable Φ) (hy : y ∈ S)
    (hyC : y ∈ convexHull ℝ (range Φ)) : y ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) := by
  obtain ⟨z, rfl, hz⟩ := exists_mem_inter_affineSpan hΦ (convex_singleton y)
    (let ⟨μ, hμ, _⟩ := exists_mem_meanNull_integral_eq hyC (mem_singleton y); ⟨μ, hμ⟩)
  exact affineSpan_mono ℝ (image_mono (effectiveDomain_mono (singleton_subset_iff.2 hy))) hz

/-- **The support function at an attained maximum**: if `y ∈ S` is in the convex hull of the range
of a measurable `Φ` and `⟪λ, z⟫ ≤ ⟪λ, y⟫` for every `z ∈ S`, the support function at `λ` is
`⟪λ, y⟫`. -/
lemma meanSupport_eq_inner (hΦ : Measurable Φ) (hy : y ∈ S) (hyC : y ∈ convexHull ℝ (range Φ))
    (hmax : ∀ z ∈ S, ⟪l, z⟫ ≤ ⟪l, y⟫) : meanSupport Φ S l = ((⟪l, y⟫ : ℝ) : EReal) :=
  (meanSupport_le fun z hz _ ↦ EReal.coe_le_coe_iff.2 (hmax z hz)).antisymm
    (le_meanSupport hy (mem_affineSpan_effectiveDomain hΦ hy hyC))

/-- **A criterion for maximal bets**, which contains the case of an equality constraint of
Corollary 1 of [Cle26b]: let `λ` be a bet of the null of a mean of a measurable `Φ` in a convex set
`S`. If the support function at `λ` is `⟪λ, y⟫` for some `y ∈ S`, and every point of the effective
domain is charged by some law of mean `y`, then `λ` is a maximal bet. -/
lemma mem_maximalBets_of_meanSupport_eq_inner (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hl : l ∈ meanBets Φ S) (hy : y ∈ S) (hD : effectiveDomain Φ S ⊆ effectiveDomain Φ {y})
    (hσ : meanSupport Φ S l = ((⟪l, y⟫ : ℝ) : EReal)) : l ∈ maximalBets Φ S := by
  refine mem_maximalBets_of_forall_exists_lintegral_eq_one hΦ hS hl fun x hx ↦ ?_
  obtain ⟨μ, hμ, hμx⟩ := hD hx
  have := hμ.1
  have hμS : μ ∈ meanNull Φ S := meanNull_mono (singleton_subset_iff.2 hy) hμ
  refine ⟨μ, hμS, hμx, ?_⟩
  have hae : affineEVar Φ S l =ᵐ[μ] fun x ↦ ENNReal.ofReal (1 + ⟪l, Φ x⟫ - ⟪l, y⟫) :=
    (ae_mem_effectiveDomain hΦ hS hμS).mono fun z hz ↦ affineEVar_of_meanSupport_eq hz hσ
  have h₁ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫) μ :=
    (integrable_const 1).add (hμ.2.1.const_inner l)
  have h₂ : Integrable (fun x ↦ 1 + ⟪l, Φ x⟫ - ⟪l, y⟫) μ := h₁.sub (integrable_const _)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal h₂]
  · rw [integral_sub h₁ (integrable_const _), integral_add (integrable_const 1)
      (hμ.2.1.const_inner l), integral_inner hμ.2.1, mem_singleton_iff.1 hμ.2.2]
    simp
  · filter_upwards [ae_mem_effectiveDomain hΦ hS hμS] with z hz
    have := (mem_meanBets_iff_of_meanSupport_eq hσ).1 hl z hz
    simp only [Pi.zero_apply]
    linarith

end ProbabilityTheory
