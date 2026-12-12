/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass
import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.AttainedSupport

/-!
# §6: bounded multivariate mean

On the closed unit ball of `ℝ^d`, with `Φ` the inclusion and `S` the closed ball of radius
`ε ∈ [0, 1)`: the effective domain is the whole ball, the support function is `ε ‖λ‖`, the bets
form the closed ball of radius `1 / (1 + ε)`, the affine e-variables are `1 + ⟪λ, x⟫ - ε ‖λ‖`, and
every bet is maximal [Cle26b, §6, bounded multivariate mean].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Bounded multivariate mean** [Cle26b, §6]. -/
theorem example_bounded_mean {d : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let Φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ x
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ε
    effectiveDomain Φ S = univ ∧ (∀ l, meanSupport Φ S l = ((ε * ‖l‖ : ℝ) : EReal)) ∧
      meanBets Φ S = Metric.closedBall 0 (1 + ε)⁻¹ ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x =
        ENNReal.ofReal (1 + ⟪l, (x : EuclideanSpace ℝ (Fin d))⟫ - ε * ‖l‖)) ∧
      maximalBets Φ S = meanBets Φ S := by
  intro Φ S
  have hΦ : Measurable Φ := measurable_subtypeVal
  have hS : Convex ℝ S := convex_closedBall 0 ε
  have hrange : range Φ = Metric.closedBall 0 1 := Subtype.range_coe
  -- the laws of mean `y`, for any `y` with `‖y‖ ≤ ε`, charge every point
  have hcharge : ∀ y ∈ S, effectiveDomain Φ {y} = univ := by
    intro y hy
    refine eq_univ_of_forall fun x ↦ mem_effectiveDomain_iff.2
      ⟨y, rfl, (1 - ε) / (1 + ε), div_pos (by linarith) (by linarith), subset_convexHull ℝ _ ?_⟩
    have hx : ‖Φ x‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    have hy' : ‖y‖ ≤ ε := mem_closedBall_zero_iff.1 hy
    have hδ : 0 ≤ (1 - ε) / (1 + ε) := div_nonneg (by linarith) (by linarith)
    rw [hrange, mem_closedBall_zero_iff]
    calc ‖y + ((1 - ε) / (1 + ε)) • (y - Φ x)‖
        ≤ ‖y‖ + (1 - ε) / (1 + ε) * ‖y - Φ x‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg hδ]
      _ ≤ ε + (1 - ε) / (1 + ε) * (ε + 1) := by
          have := (norm_sub_le y (Φ x)).trans (add_le_add hy' hx)
          gcongr
      _ = 1 := by field_simp; ring
  have hD : effectiveDomain Φ S = univ :=
    effectiveDomain_eq_univ_of_mem (Metric.mem_closedBall_self hε₀)
      (hcharge 0 (Metric.mem_closedBall_self hε₀))
  -- the point of `S` in the direction of `l`, where the support function is attained
  have hmem (l : EuclideanSpace ℝ (Fin d)) : (ε * ‖l‖⁻¹) • l ∈ S := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hε₀ inv_mul_le_one
  have hinner (l : EuclideanSpace ℝ (Fin d)) : ⟪l, (ε * ‖l‖⁻¹) • l⟫ = ε * ‖l‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖l‖ 0 with h | h
    · simp [h]
    · field_simp
  have hσ' (l : EuclideanSpace ℝ (Fin d)) :
      meanSupport Φ S l = ((⟪l, (ε * ‖l‖⁻¹) • l⟫ : ℝ) : EReal) := by
    refine meanSupport_eq_inner hΦ (hmem l) (subset_convexHull ℝ _ ?_) fun z hz ↦ ?_
    · rw [hrange]
      exact Metric.closedBall_subset_closedBall hε₁.le (hmem l)
    · rw [hinner, mul_comm]
      exact (real_inner_le_norm l z).trans (by gcongr; exact mem_closedBall_zero_iff.1 hz)
  have hσ (l : EuclideanSpace ℝ (Fin d)) : meanSupport Φ S l = ((ε * ‖l‖ : ℝ) : EReal) := by
    rw [hσ', hinner]
  refine ⟨hD, hσ, ?_, fun l _ x ↦ affineEVar_of_meanSupport_eq (hD ▸ mem_univ x) (hσ l),
    maximalBets_subset_meanBets.antisymm fun l hl ↦ mem_maximalBets_of_meanSupport_eq_inner hΦ hS hl
      (hmem l) (by rw [hcharge _ (hmem l)]; exact subset_univ _) (hσ' l)⟩
  -- the smallest value of `1 + ⟪l, x⟫ - ε ‖l‖` on the unit ball is `1 - (1 + ε) ‖l‖`
  ext l
  rw [mem_meanBets_iff_of_meanSupport_eq (hσ l), hD, mem_closedBall_zero_iff, ← one_div,
    le_div_iff₀ (by linarith)]
  refine ⟨fun h ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx : -(‖l‖⁻¹ • l) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have := h ⟨_, hx⟩ (mem_univ _)
    have hl : ⟪l, -(‖l‖⁻¹ • l)⟫ = -‖l‖ := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖l‖ 0 with h | h
      · simp [h]
      · field_simp
    change ε * ‖l‖ ≤ 1 + ⟪l, -(‖l‖⁻¹ • l)⟫ at this
    rw [hl] at this
    linarith
  · have hx : ‖Φ x‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    have := neg_le_of_abs_le (abs_real_inner_le_norm l (Φ x))
    have := mul_le_of_le_one_right (norm_nonneg l) hx
    linarith

end Clerico2026Sequential
