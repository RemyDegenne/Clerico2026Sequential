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
# §6: median

On `ℝ`, with `Φ x = (𝟙{x < q}, 𝟙{x > q})` and `S = (-∞, 1/2]²`, the conditional null says that `q`
is a conditional median. The effective domain is `ℝ`, the support function is `(a + b) / 2` for
`a, b ≥ 0` and `∞` otherwise, the bets are the `(a, b)` with `a, b ≥ 0` and `a + b ≤ 2`, the affine
e-variables are `1 + a (𝟙{x < q} - 1/2) + b (𝟙{x > q} - 1/2)`, and the maximal bets are those
with `a = 0` or `b = 0` [Cle26b, §6, median].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- **Median** [Cle26b, §6]. -/
theorem example_median (q : ℝ) :
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      !₂[if x < q then 1 else 0, if q < x then 1 else 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
    effectiveDomain Φ S = univ ∧
      (∀ l : EuclideanSpace ℝ (Fin 2), meanSupport Φ S l =
        if 0 ≤ l 0 ∧ 0 ≤ l 1 then (((l 0 + l 1) / 2 : ℝ) : EReal) else ⊤) ∧
      meanBets Φ S = {l | 0 ≤ l 0 ∧ 0 ≤ l 1 ∧ l 0 + l 1 ≤ 2} ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x = ENNReal.ofReal
        (1 + l 0 * ((if x < q then 1 else 0) - 1 / 2) + l 1 * ((if q < x then 1 else 0) - 1 / 2))) ∧
      maximalBets Φ S = {l | l ∈ meanBets Φ S ∧ (l 0 = 0 ∨ l 1 = 0)} := by
  intro Φ S
  have hΦ : Measurable Φ := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i ↦ ?_)
    fin_cases i
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hS : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    simp only [S, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    constructor <;> nlinarith
  have hinner (l y : EuclideanSpace ℝ (Fin 2)) : ⟪l, y⟫ = l 0 * y 0 + l 1 * y 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  -- the three values of `Φ`, at points `q - 1 < q < q + 1`
  have hl : Φ (q - 1) = !₂[1, 0] := by simp [Φ]
  have hm : Φ q = !₂[0, 0] := by simp [Φ]
  have hr : Φ (q + 1) = !₂[0, 1] := by simp [Φ]
  -- the convex hull of the range of `Φ` is the triangle of these values
  have htri (y : EuclideanSpace ℝ (Fin 2)) (h₀ : 0 ≤ y 0) (h₁ : 0 ≤ y 1) (h₂ : y 0 + y 1 ≤ 1) :
      y ∈ convexHull ℝ (range Φ) := by
    have hC := convex_convexHull ℝ (range Φ)
    have := hC.sum_mem (t := Finset.univ) (w := ![y 0, y 1, 1 - y 0 - y 1])
      (z := ![Φ (q - 1), Φ (q + 1), Φ q])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (mem_range_self _))
    convert this using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, hl, hm, hr]
  -- the laws with mean `y`, for any `y` in the interior of the triangle, charge every point
  have hcharge (y : EuclideanSpace ℝ (Fin 2)) (h₀ : 1 / 4 ≤ y 0) (h₁ : 1 / 4 ≤ y 1)
      (h₂ : y 0 + y 1 ≤ 3 / 4) : effectiveDomain Φ {y} = univ := by
    refine eq_univ_of_forall fun x ↦ mem_effectiveDomain_iff.2 ⟨y, rfl, 1 / 3, by norm_num, ?_⟩
    have h0 : Φ x 0 = if x < q then 1 else 0 := rfl
    have h1 : Φ x 1 = if q < x then 1 else 0 := rfl
    refine htri _ ?_ ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h0, h1] <;>
      split_ifs <;> linarith
  have hD : effectiveDomain Φ S = univ :=
    effectiveDomain_eq_univ_of_mem (y := !₂[1 / 4, 1 / 4]) (by simp [S]; norm_num)
      (hcharge _ (by simp) (by simp) (by simp; norm_num))
  -- the affine span of the values of `Φ` is the whole plane
  have hspan (y : EuclideanSpace ℝ (Fin 2)) : y ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) := by
    have hmem (x : ℝ) : Φ x ∈ affineSpan ℝ (Φ '' effectiveDomain Φ S) :=
      subset_affineSpan ℝ _ (mem_image_of_mem Φ (hD ▸ mem_univ x))
    convert AffineSubspace.smul_vsub_vadd_mem _ (y 0) (hmem (q - 1)) (hmem q)
      (AffineSubspace.smul_vsub_vadd_mem _ (y 1) (hmem (q + 1)) (hmem q) (hmem q)) using 1
    ext i
    fin_cases i <;> simp [hl, hm, hr]
  have hσ (l : EuclideanSpace ℝ (Fin 2)) (h₀ : 0 ≤ l 0) (h₁ : 0 ≤ l 1) :
      meanSupport Φ S l = (((l 0 + l 1) / 2 : ℝ) : EReal) := by
    rw [meanSupport_eq_inner (y := !₂[1 / 2, 1 / 2]) hΦ (by simp [S])
      (htri _ (by simp) (by simp) (by simp; norm_num)) fun z hz ↦ ?_, hinner]
    · congr 1
      simp
      ring
    · obtain ⟨hz₀, hz₁⟩ := hz
      rw [hinner, hinner]
      exact add_le_add (mul_le_mul_of_nonneg_left hz₀ h₀) (mul_le_mul_of_nonneg_left hz₁ h₁)
  -- a negative coordinate makes the support function infinite, as `S` is unbounded below
  have hσtop (l : EuclideanSpace ℝ (Fin 2)) (h : ¬(0 ≤ l 0 ∧ 0 ≤ l 1)) :
      meanSupport Φ S l = ⊤ := by
    refine EReal.eq_top_iff_forall_lt _ |>.2 fun c ↦ ?_
    obtain ⟨y, hy, hcy⟩ : ∃ y ∈ S, c < ⟪l, y⟫ := by
      rcases not_and_or.1 h with h | h <;> rw [not_le] at h
      · refine ⟨!₂[(|c| + 1) / l 0, 0], ?_, ?_⟩
        · have := div_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ |c| + 1) h.le
          exact ⟨by simpa using this.trans (by norm_num), by simp⟩
        · rw [hinner]
          simpa [mul_div_cancel₀ _ h.ne] using (le_abs_self c).trans_lt (lt_add_one _)
      · refine ⟨!₂[0, (|c| + 1) / l 1], ?_, ?_⟩
        · have := div_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ |c| + 1) h.le
          exact ⟨by simp, by simpa using this.trans (by norm_num)⟩
        · rw [hinner]
          simpa [mul_div_cancel₀ _ h.ne] using (le_abs_self c).trans_lt (lt_add_one _)
    exact (EReal.coe_lt_coe_iff.2 hcy).trans_le (le_meanSupport hy (hspan y))
  have hbets (l : EuclideanSpace ℝ (Fin 2)) :
      l ∈ meanBets Φ S ↔ 0 ≤ l 0 ∧ 0 ≤ l 1 ∧ l 0 + l 1 ≤ 2 := by
    by_cases h : 0 ≤ l 0 ∧ 0 ≤ l 1
    · rw [mem_meanBets_iff_of_meanSupport_eq (hσ l h.1 h.2), hD]
      refine ⟨fun hb ↦ ⟨h.1, h.2, ?_⟩, fun hb x _ ↦ ?_⟩
      · have := hb q (mem_univ q)
        rw [hinner, hm] at this
        simp at this
        linarith
      · rw [hinner]
        have h0 : 0 ≤ Φ x 0 := by simp only [Φ]; simp; split_ifs <;> norm_num
        have h1 : 0 ≤ Φ x 1 := by simp only [Φ]; simp; split_ifs <;> norm_num
        have := mul_nonneg h.1 h0
        have := mul_nonneg h.2 h1
        linarith
    · refine ⟨fun hb ↦ ?_, fun hb ↦ absurd ⟨hb.1, hb.2.1⟩ h⟩
      have := hb q (hD ▸ mem_univ q)
      rw [hσtop l h, top_le_iff] at this
      exact absurd this (EReal.coe_ne_top _)
  have he (l : EuclideanSpace ℝ (Fin 2)) (hl : l ∈ meanBets Φ S) (x : ℝ) :
      affineEVar Φ S l x = ENNReal.ofReal (1 + l 0 * ((if x < q then 1 else 0) - 1 / 2) +
        l 1 * ((if q < x then 1 else 0) - 1 / 2)) := by
    have hl' := (hbets l).1 hl
    rw [affineEVar_of_meanSupport_eq (hD ▸ mem_univ x) (hσ l hl'.1 hl'.2.1), hinner]
    have h0 : Φ x 0 = if x < q then 1 else 0 := rfl
    have h1 : Φ x 1 = if q < x then 1 else 0 := rfl
    rw [h0, h1]
    congr 1
    ring
  refine ⟨hD, fun l ↦ ?_, ext hbets, he, ext fun l ↦ ⟨fun hl ↦ ⟨hl.1, ?_⟩, fun ⟨hl, h⟩ ↦ ?_⟩⟩
  · split_ifs with h
    exacts [hσ l h.1 h.2, hσtop l h]
  · -- a bet with two positive coordinates is below the bet with their minimum `c` subtracted, and
    -- strictly below at `q`
    obtain ⟨h₀, h₁, h₂⟩ := (hbets l).1 hl.1
    by_contra! h
    set c := min (l 0) (l 1) with hc_def
    have hc : 0 < c := lt_min (h₀.lt_of_ne' h.1) (h₁.lt_of_ne' h.2)
    set η : EuclideanSpace ℝ (Fin 2) := !₂[l 0 - c, l 1 - c] with hη_def
    have hη₀ : η 0 = l 0 - c := rfl
    have hη₁ : η 1 = l 1 - c := rfl
    have hη : η ∈ meanBets Φ S := by
      have := min_le_left (l 0) (l 1)
      have := min_le_right (l 0) (l 1)
      rw [hbets, hη₀, hη₁]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hle := hl.2.eventuallyLE (isEVar_affineEVar hΦ hS hη) (Eventually.of_forall fun x ↦ ?_)
    · have := eventually_top.1 hle q
      rw [he l hl.1, he η hη, hη₀, hη₁, ENNReal.ofReal_le_ofReal_iff] at this
      · simp at this
        linarith
      · simp
        linarith
    · rw [he l hl.1, he η hη, hη₀, hη₁]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs <;> linarith
  · -- the support function is attained at a mean in the interior of the triangle
    have hl' := (hbets l).1 hl
    rcases h with h | h
    · have hy : (!₂[1 / 4, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ S := ⟨by simp; norm_num, by simp⟩
      refine mem_maximalBets_of_meanSupport_eq_inner hΦ hS hl hy ?_ ?_
      · rw [hcharge _ (by simp) (by simp; norm_num) (by simp; norm_num)]
        exact subset_univ _
      · rw [hσ l hl'.1 hl'.2.1, hinner, h]
        congr 1
        simp
        ring
    · have hy : (!₂[1 / 2, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ S := ⟨by simp, by simp; norm_num⟩
      refine mem_maximalBets_of_meanSupport_eq_inner hΦ hS hl hy ?_ ?_
      · rw [hcharge _ (by simp; norm_num) (by simp) (by simp; norm_num)]
        exact subset_univ _
      · rw [hσ l hl'.1 hl'.2.1, hinner, h]
        congr 1
        simp
        ring

end Clerico2026Sequential
