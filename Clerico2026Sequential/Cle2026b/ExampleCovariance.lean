/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass
import Clerico2026Sequential.Cle2026b.OuterSquare
import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.AttainedSupport

/-!
# §6: zero mean under a covariance bound

On `ℝ^d`, with `Φ x = (x, x xᵀ)` (matrices as vectors of `ℝ^{d × d}`, with the trace inner
product) and `S = {0} × {M : 0 ⪯ M ⪯ I}`: the effective domain is `ℝ^d`; a pair `(a, A)` is a bet
exactly when the block matrix `[[A_s, a/2], [aᵀ/2, 1 - tr A]]` is positive semidefinite, with
`A_s = (A + Aᵀ) / 2` the symmetric part of `A`; the affine e-variables are
`1 + ⟪a, x⟫ + xᵀ A x - tr A`; and every bet is maximal [Cle26b, §6, zero mean under a covariance
bound]. The paper takes `A` symmetric; a general `A` acts through its symmetric part. The paper's
formula for the support function is not stated.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-- A quadratic polynomial that is nonnegative on the real line has a nonnegative leading
coefficient. -/
private lemma nonneg_of_forall_quadratic_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ c + s * b + s ^ 2 * a) : 0 ≤ a := by
  by_contra! ha
  have hs : 0 ≤ (|c| + 1) / -a := div_nonneg (by positivity) (by linarith)
  have h₁ := h √((|c| + 1) / -a)
  have h₂ := h (-√((|c| + 1) / -a))
  rw [neg_sq, Real.sq_sqrt hs] at h₂
  rw [Real.sq_sqrt hs] at h₁
  have h₃ : (|c| + 1) / -a * a = -(|c| + 1) := by field_simp [ha.ne]
  have := le_abs_self c
  linarith

/-- **Zero mean under a covariance bound** [Cle26b, §6]. -/
theorem example_covariance (d : ℕ) :
    let V := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d))
    let mat : EuclideanSpace ℝ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ A (i, j)
    let Φ : EuclideanSpace ℝ (Fin d) → V := fun x ↦
      WithLp.toLp 2 (x, WithLp.toLp 2 fun ij : Fin d × Fin d ↦ x ij.1 * x ij.2)
    let S : Set V :=
      {y | y.ofLp.1 = 0 ∧ (mat y.ofLp.2).PosSemidef ∧ (1 - mat y.ofLp.2).PosSemidef}
    effectiveDomain Φ S = univ ∧
      (∀ l : V, l ∈ meanBets Φ S ↔
        (Matrix.fromBlocks ((2 : ℝ)⁻¹ • (mat l.ofLp.2 + (mat l.ofLp.2).transpose))
        (Matrix.of fun i (_ : Unit) ↦ l.ofLp.1 i / 2) (Matrix.of fun (_ : Unit) j ↦ l.ofLp.1 j / 2)
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ 1 - (mat l.ofLp.2).trace)).PosSemidef) ∧
      (∀ l ∈ meanBets Φ S, ∀ x, affineEVar Φ S l x = ENNReal.ofReal
        (1 + ⟪l.ofLp.1, x⟫ + ∑ i, ∑ j, l.ofLp.2 (i, j) * x i * x j - (mat l.ofLp.2).trace)) ∧
      maximalBets Φ S = meanBets Φ S := by
  intro V mat Φ S
  have hΦ : Measurable Φ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_id.prodMk measurable_outerSq)
  have hΦ' (x : EuclideanSpace ℝ (Fin d)) : Φ x = WithLp.toLp 2 (x, outerSq x) := rfl
  have hS : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    have h₁ := convex_setOf_posSemidef hy.2.1 hz.2.1 ha hb hab
    have h₂ := convex_setOf_smul_one_sub_posSemidef (ι := Fin d) 1
      (by simpa using hy.2.2) (by simpa using hz.2.2) ha hb hab
    rw [mem_ofPred_eq, one_smul] at h₂
    have h₀ : a • y.ofLp.1 + b • z.ofLp.1 = 0 := by rw [hy.1, hz.1, smul_zero, smul_zero, add_zero]
    exact ⟨h₀, h₁, h₂⟩
  have hS_iff (M : EuclideanSpace ℝ (Fin d × Fin d)) (hM : ∀ i j, M (i, j) = M (j, i)) :
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), M) ∈ S ↔
        (∀ x, 0 ≤ ⟪M, outerSq x⟫) ∧ ∀ x, ⟪M, outerSq x⟫ ≤ ‖x‖ ^ 2 := by
    have h₁ := posSemidef_iff_inner_outerSq M
    have h₂ := smul_one_sub_posSemidef_iff hM 1
    simp only [one_smul, one_mul] at h₂
    rw [and_iff_right hM] at h₁
    rw [← h₁, ← h₂]
    exact and_iff_right rfl
  -- the mean `(0, N)` is in the convex hull of the range of `Φ` for a positive semidefinite `N`
  have hhull (N : EuclideanSpace ℝ (Fin d × Fin d)) (hN : ∀ i j, N (i, j) = N (j, i))
      (hN₀ : ∀ x, 0 ≤ ⟪N, outerSq x⟫) :
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), N) ∈ convexHull ℝ (range Φ) := by
    have hC := convex_convexHull ℝ (range Φ)
    have hΦC (x : EuclideanSpace ℝ (Fin d)) : Φ x ∈ convexHull ℝ (range Φ) :=
      subset_convexHull ℝ _ (mem_range_self x)
    have hone (x : EuclideanSpace ℝ (Fin d)) :
        WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), outerSq x) ∈ convexHull ℝ (range Φ) := by
      convert hC (hΦC x) (hΦC (-x)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) using 1
      rw [hΦ', hΦ', outerSq_neg, ← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      congr 1
      ext i
      · simp
      · simp
        ring
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · convert hΦC 0 using 1
      rw [hΦ']
      congr 2
      ext ij
      exact ij.1.elim0
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq_sum_smul hN
    have hd' : (d : ℝ) ≠ 0 := by positivity
    convert hC.sum_mem (t := Finset.univ) (w := fun _ : Fin d ↦ (d : ℝ)⁻¹)
      (z := fun k ↦ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
        outerSq (√(d * ⟪N, outerSq (b k)⟫) • b k)))
      (fun _ _ ↦ by positivity) (by simp [hd']) (fun k _ ↦ hone _) using 1
    let L : EuclideanSpace ℝ (Fin d × Fin d) →ₗ[ℝ] V :=
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
    change L N = ∑ k, (d : ℝ)⁻¹ • L (outerSq (√(d * ⟪N, outerSq (b k)⟫) • b k))
    conv_lhs => rw [hb, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [outerSq_smul, Real.sq_sqrt (mul_nonneg (by positivity) (hN₀ _)), map_smul, map_smul,
      smul_smul, inv_mul_cancel_left₀ hd']
  have hI : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), idVec (Fin d)) ∈ S :=
    (hS_iff _ fun i j ↦ by simp [eq_comm]).2
      ⟨fun x ↦ by rw [inner_idVec_outerSq]; positivity, fun x ↦ (inner_idVec_outerSq x).le⟩
  -- the laws of mean `0` and covariance `I` charge every point
  have hcharge : effectiveDomain Φ {WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
      idVec (Fin d))} = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    set p : ℝ := 1 / (2 * (2 + ‖x‖ ^ 2)) with hp_def
    have hp : 0 < p := by positivity
    have hp₁ : 2 * p < 1 := by
      rw [hp_def, mul_one_div, div_lt_one (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    have hpx : 2 * p * ‖x‖ ^ 2 ≤ 1 := by
      rw [hp_def, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    have hp₂ : 1 - 2 * p ≠ 0 := by linarith
    have hp₃ : 1 - p ≠ 0 := by linarith
    -- the covariance left for the other points, once `x` and `-x` have mass `p`
    have hN := hhull ((1 - 2 * p)⁻¹ • (idVec (Fin d) - (2 * p) • outerSq x))
      (fun i j ↦ by simp [eq_comm, mul_comm]) fun t ↦ by
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_idVec_outerSq,
          inner_outerSq_outerSq]
        have h₁ : ⟪x, t⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := by
          rw [← mul_pow]
          exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm x t)) (real_inner_le_norm x t)
        refine mul_nonneg (inv_nonneg.2 (by linarith)) ?_
        nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 2 * p),
          mul_le_mul_of_nonneg_right hpx (sq_nonneg ‖t‖)]
    have hz := convex_convexHull ℝ (range Φ) (subset_convexHull ℝ _ (mem_range_self (-x))) hN
      (a := p / (1 - p)) (b := (1 - 2 * p) / (1 - p)) (div_nonneg hp.le (by linarith))
      (div_nonneg (by linarith) (by linarith)) (by field_simp; ring)
    refine mem_effectiveDomain_of_combination_mem hp (by linarith) hz ?_
    rw [mem_singleton_iff, hΦ', hΦ', outerSq_neg]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change p • x + (1 - p) • ((p / (1 - p)) • -x + ((1 - 2 * p) / (1 - p)) • 0) = 0
      match_scalars
      field_simp
      ring
    · change p • outerSq x + (1 - p) • ((p / (1 - p)) • outerSq x + ((1 - 2 * p) / (1 - p)) •
        ((1 - 2 * p)⁻¹ • (idVec (Fin d) - (2 * p) • outerSq x))) = idVec (Fin d)
      rw [smul_smul ((1 - 2 * p) / (1 - p)), div_mul_eq_mul_div, mul_inv_cancel₀ hp₂]
      match_scalars <;> field_simp; ring
  have hD : effectiveDomain Φ S = univ := effectiveDomain_eq_univ_of_mem hI hcharge
  have hinner (l : V) (m : EuclideanSpace ℝ (Fin d)) (M : EuclideanSpace ℝ (Fin d × Fin d)) :
      ⟪l, WithLp.toLp 2 (m, M)⟫ = ⟪l.ofLp.1, m⟫ + ⟪l.ofLp.2, M⟫ := rfl
  have hinnerΦ (l : V) (x : EuclideanSpace ℝ (Fin d)) :
      ⟪l, Φ x⟫ = ⟪l.ofLp.1, x⟫ + ⟪l.ofLp.2, outerSq x⟫ := rfl
  have htr (l : V) : ⟪l, WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), idVec (Fin d))⟫ =
      (mat l.ofLp.2).trace := by rw [hinner, inner_zero_right, zero_add, inner_idVec]
  -- the support function of a matrix with nonnegative quadratic form is attained at the identity
  have hσ (l : V) (hl : ∀ x, 0 ≤ ⟪l.ofLp.2, outerSq x⟫) :
      meanSupport Φ S l = ((⟪l, WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
        idVec (Fin d))⟫ : ℝ) : EReal) := by
    refine meanSupport_eq_inner hΦ hI (hhull _ (fun i j ↦ by simp [eq_comm]) fun x ↦ by
      rw [inner_idVec_outerSq]; positivity) fun z hz ↦ ?_
    obtain ⟨hz₁, hz₂, hz₃⟩ := hz
    have hsymm := ((posSemidef_iff_inner_outerSq _).1 hz₂).1
    have h := (smul_one_sub_posSemidef_iff hsymm 1).1 (by simpa using hz₃)
    have h₁ : ⟪l, z⟫ = ⟪l.ofLp.2, z.ofLp.2⟫ := by
      change ⟪l.ofLp.1, z.ofLp.1⟫ + ⟪l.ofLp.2, z.ofLp.2⟫ = _
      rw [hz₁, inner_zero_right, zero_add]
    rw [h₁, hinner, inner_zero_right, zero_add, ← sub_nonneg, ← inner_sub_right]
    refine inner_nonneg_of_forall_inner_outerSq_nonneg hl (fun i j ↦ ?_) fun x ↦ ?_
    · simp only [PiLp.sub_apply, idVec_apply, hsymm i j, eq_comm]
    · rw [inner_sub_left, inner_idVec_outerSq]
      linarith [h x]
  -- a bet has a nonnegative quadratic form, and its factor is nonnegative
  have hbets (l : V) : l ∈ meanBets Φ S ↔ (∀ x, 0 ≤ ⟪l.ofLp.2, outerSq x⟫) ∧
      ∀ x, 0 ≤ 1 + ⟪l.ofLp.1, x⟫ + ⟪l.ofLp.2, outerSq x⟫ - (mat l.ofLp.2).trace := by
    refine ⟨fun hl ↦ ?_, fun ⟨hl₀, hl⟩ ↦ ?_⟩
    · have h (x : EuclideanSpace ℝ (Fin d)) :
          0 ≤ 1 + ⟪l.ofLp.1, x⟫ + ⟪l.ofLp.2, outerSq x⟫ - (mat l.ofLp.2).trace := by
        have h₁ := (le_meanSupport (l := l) hI (mem_affineSpan_effectiveDomain hΦ hI
          (hhull _ (fun i j ↦ by simp [eq_comm]) fun x ↦ by
            rw [inner_idVec_outerSq]; positivity))).trans (hl x (hD ▸ mem_univ x))
        rw [EReal.coe_le_coe_iff, htr, hinnerΦ] at h₁
        linarith
      refine ⟨fun x ↦ nonneg_of_forall_quadratic_nonneg (b := ⟪l.ofLp.1, x⟫)
        (c := 1 - (mat l.ofLp.2).trace) fun s ↦ ?_, h⟩
      have := h (s • x)
      rw [outerSq_smul, real_inner_smul_right, real_inner_smul_right] at this
      linarith
    · rw [mem_meanBets_iff_of_meanSupport_eq (hσ l hl₀)]
      intro x _
      rw [htr, hinnerΦ]
      linarith [hl x]
  refine ⟨hD, fun l ↦ ?_, fun l hl x ↦ ?_, maximalBets_subset_meanBets.antisymm fun l hl ↦
    mem_maximalBets_of_meanSupport_eq_inner hΦ hS hl hI (hcharge ▸ subset_univ _)
      (hσ l ((hbets l).1 hl).1)⟩
  · -- the block matrix has quadratic form `(x, t) ↦ xᵀ A x + t a ⬝ x + t² (1 - tr A)`
    have hq (v : Fin d ⊕ Unit → ℝ) : star v ⬝ᵥ (Matrix.fromBlocks
        ((2 : ℝ)⁻¹ • (mat l.ofLp.2 + (mat l.ofLp.2).transpose))
        (Matrix.of fun i (_ : Unit) ↦ l.ofLp.1 i / 2) (Matrix.of fun (_ : Unit) j ↦ l.ofLp.1 j / 2)
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ 1 - (mat l.ofLp.2).trace)).mulVec v =
        (1 - (mat l.ofLp.2).trace) * v (Sum.inr ()) ^ 2 +
          v (Sum.inr ()) * ⟪l.ofLp.1, WithLp.toLp 2 (v ∘ Sum.inl)⟫ +
          ⟪l.ofLp.2, outerSq (WithLp.toLp 2 (v ∘ Sum.inl))⟫ := by
      have h₁ : ∑ i, ∑ j, v (Sum.inl i) * (l.ofLp.2 (j, i) * v (Sum.inl j)) =
          ∑ i, ∑ j, v (Sum.inl i) * (l.ofLp.2 (i, j) * v (Sum.inl j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h₂ : ∑ i, l.ofLp.1 i / 2 * v (Sum.inl i) + ∑ i, v (Sum.inl i) * (l.ofLp.1 i / 2) =
          ∑ i, v (Sum.inl i) * l.ofLp.1 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [inner_outerSq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Function.comp_apply, mat]
      have h₃ : ∑ i, v (Sum.inl i) *
          (∑ j, 2⁻¹ * (l.ofLp.2 (i, j) + l.ofLp.2 (j, i)) * v (Sum.inl j) +
            l.ofLp.1 i / 2 * v (Sum.inr ())) =
          2⁻¹ * ∑ i, ∑ j, v (Sum.inl i) * (l.ofLp.2 (i, j) * v (Sum.inl j)) +
            2⁻¹ * ∑ i, ∑ j, v (Sum.inl i) * (l.ofLp.2 (j, i) * v (Sum.inl j)) +
            (∑ i, v (Sum.inl i) * (l.ofLp.1 i / 2)) * v (Sum.inr ()) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, mul_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      have h₄ : ∑ i, ∑ j, l.ofLp.2 (i, j) * v (Sum.inl i) * v (Sum.inl j) =
          ∑ i, ∑ j, v (Sum.inl i) * (l.ofLp.2 (i, j) * v (Sum.inl j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← h₂, PUnit.default_eq_unit, h₃, h₁, h₄]
      ring
    rw [hbets, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [hq]
    refine ⟨fun ⟨hl₀, hl⟩ ↦ ⟨?_, fun v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
    · refine Matrix.IsHermitian.fromBlocks ?_ ?_ ?_
      · exact Matrix.IsHermitian.ext fun i j ↦ by simp [add_comm]
      · ext i j
        simp
      · exact Matrix.IsHermitian.ext fun i j ↦ by simp
    · rcases eq_or_ne (v (Sum.inr ())) 0 with ht | ht
      · simpa [ht] using hl₀ _
      · have := mul_nonneg (sq_nonneg (v (Sum.inr ())))
          (hl ((v (Sum.inr ()))⁻¹ • WithLp.toLp 2 (v ∘ Sum.inl)))
        rw [outerSq_smul, real_inner_smul_right, real_inner_smul_right] at this
        convert this using 1
        field_simp
        ring
    · simpa using h (Sum.elim x.ofLp fun _ ↦ 0)
    · have := h (Sum.elim x.ofLp fun _ ↦ 1)
      simp only [Sum.elim_inr, Sum.elim_comp_inl, one_pow, mul_one, one_mul, WithLp.toLp_ofLp]
        at this
      linarith
  · rw [affineEVar_of_meanSupport_eq (hD ▸ mem_univ x) (hσ l ((hbets l).1 hl).1), htr, hinnerΦ,
      inner_outerSq, add_assoc]

end Clerico2026Sequential
