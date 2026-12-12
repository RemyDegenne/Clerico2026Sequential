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
# §6 and Appendix A: axial concentration on the sphere

On the unit sphere of `ℝ³`, with `Φ x = x xᵀ` (matrices as vectors of `ℝ^{3 × 3}`, with the trace
inner product) and `S` the positive semidefinite matrices of trace `1` with `M ⪯ ρ I`, for
`ρ ∈ [1/3, 1)`: the effective domain is the sphere; for `ρ ≥ 1/2` the maximal affine e-variables
are the `1 + β ((⟪u, x⟫)² - ρ)` with `u` a unit vector and `β ∈ [0, 1/ρ]`, a strict subset of the
affine e-variables; for `ρ < 1/2` every bet is maximal and the affine e-variables are the
`1 + β ((⟪u, x⟫)² - ρ) + γ ((⟪v, x⟫)² - ρ)` with `u`, `v` orthogonal unit vectors, `β, γ ≥ 0` and
`β + γ ≤ 1/ρ` [Cle26b, §6, axial concentration; Appendix A]. The paper's formulas for the support
function and the bets in terms of ordered eigenvalues are not stated.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

/-! ### Matrices diagonal in an orthonormal basis

A matrix acts on symmetric matrices as a combination, with coefficients `a`, of the quadratic forms
at the vectors of an orthonormal basis `b`. The lemmas below give its support function, its
affine e-variable and a criterion for maximality in terms of `b` and `a`. -/

section Axial

/-- The statistic `x ↦ x xᵀ` on the unit sphere of `ℝ³`. -/
private noncomputable def axialStat (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  outerSq (x : EuclideanSpace ℝ (Fin 3))

/-- The positive semidefinite matrices of trace `1` at most `ρ` times the identity. -/
private def axialMeans (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  {M | (Matrix.of fun i j ↦ M (i, j)).PosSemidef ∧ (Matrix.of fun i j ↦ M (i, j)).trace = 1 ∧
    (ρ • 1 - Matrix.of fun i j ↦ M (i, j)).PosSemidef}

variable {ρ c : ℝ} {b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))} {a w : Fin 3 → ℝ}
  {l M : EuclideanSpace ℝ (Fin 3 × Fin 3)}

private lemma measurable_axialStat : Measurable axialStat :=
  measurable_outerSq.comp measurable_subtypeVal

private lemma norm_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.property

private lemma convex_axialMeans (ρ : ℝ) : Convex ℝ (axialMeans ρ) := by
  intro M hM N hN s t hs ht hst
  refine ⟨convex_setOf_posSemidef hM.1 hN.1 hs ht hst, ?_,
    convex_setOf_smul_one_sub_posSemidef ρ hM.2.2 hN.2.2 hs ht hst⟩
  rw [← inner_idVec, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_idVec,
    inner_idVec, hM.2.1, hN.2.1, mul_one, mul_one, hst]

/-- The squared coordinates of a vector in an orthonormal basis add up to its squared norm. -/
private lemma sum_inner_sq (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ∑ k, ⟪b k, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa using b.sum_sq_norm_inner_right x

private lemma symm_of_mem_axialMeans (hM : M ∈ axialMeans ρ) (i j : Fin 3) :
    M (i, j) = M (j, i) :=
  ((posSemidef_iff_inner_outerSq M).1 hM.1).1 i j

private lemma nonneg_of_mem_axialMeans (hM : M ∈ axialMeans ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ⟪M, outerSq x⟫ :=
  ((posSemidef_iff_inner_outerSq M).1 hM.1).2 x

private lemma le_of_mem_axialMeans (hM : M ∈ axialMeans ρ) (k : Fin 3) :
    ⟪M, outerSq (b k)⟫ ≤ ρ := by
  simpa using (smul_one_sub_posSemidef_iff (symm_of_mem_axialMeans hM) ρ).1 hM.2.2 (b k)

private lemma sum_of_mem_axialMeans (hM : M ∈ axialMeans ρ) :
    ∑ k, ⟪M, outerSq (b k)⟫ = 1 := by
  rw [← trace_eq_sum_inner_outerSq, hM.2.1]

/-- The matrix with eigenvectors `b` and eigenvalues `w`. -/
private noncomputable def diagMat (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (w : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  ∑ k, w k • outerSq (b k)

private lemma diagMat_symm (i j : Fin 3) : diagMat b w (i, j) = diagMat b w (j, i) := by
  simp [diagMat, WithLp.ofLp_sum, mul_comm ((b _) i)]

private lemma inner_diagMat (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪diagMat b w, outerSq x⟫ = ∑ k, w k * ⟪b k, x⟫ ^ 2 := by
  simp [diagMat, sum_inner, real_inner_smul_left, inner_outerSq_outerSq]

private lemma inner_diagMat_basis (k : Fin 3) : ⟪diagMat b w, outerSq (b k)⟫ = w k := by
  simp [inner_diagMat, OrthonormalBasis.inner_eq_ite]

private lemma trace_diagMat : (Matrix.of fun i j ↦ diagMat b w (i, j)).trace = ∑ k, w k := by
  simp [trace_eq_sum_inner_outerSq _ b, inner_diagMat_basis]

private lemma diagMat_mem_axialMeans (hw : ∀ k, 0 ≤ w k) (hwρ : ∀ k, w k ≤ ρ)
    (hw₁ : ∑ k, w k = 1) : diagMat b w ∈ axialMeans ρ := by
  refine ⟨(posSemidef_iff_inner_outerSq _).2 ⟨diagMat_symm, fun x ↦ ?_⟩, trace_diagMat.trans hw₁,
    (smul_one_sub_posSemidef_iff diagMat_symm ρ).2 fun x ↦ ?_⟩
  · rw [inner_diagMat]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  · rw [inner_diagMat, ← sum_inner_sq b, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hwρ k) (sq_nonneg _)

/-- The positive semidefinite matrices of trace `1` are in the convex hull of the `x xᵀ`. -/
private lemma mem_convexHull_axialStat (hM : ∀ i j, M (i, j) = M (j, i))
    (hM₀ : ∀ x, 0 ≤ ⟪M, outerSq x⟫) (hM₁ : (Matrix.of fun i j ↦ M (i, j)).trace = 1) :
    M ∈ convexHull ℝ (range axialStat) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq_sum_smul hM
  rw [hb]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hM₀ _)
    (by rw [← trace_eq_sum_inner_outerSq, hM₁]) fun k _ ↦ subset_convexHull ℝ _ ?_
  exact ⟨⟨b k, by simp⟩, rfl⟩

/-- The laws whose second moment matrix is positive definite charge every point. -/
private lemma effectiveDomain_singleton_diagMat (hw : ∀ k, 0 < w k) (hw₁ : ∑ k, w k = 1) :
    effectiveDomain axialStat {diagMat b w} = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, hp, hpw⟩ : ∃ p, 0 < p ∧ ∀ k, p ≤ w k :=
    ⟨min (w 0) (min (w 1) (w 2)), by simp [hw], fun k ↦ by fin_cases k <;> simp⟩
  have hp₁ : p < 1 := by
    rw [Fin.sum_univ_three] at hw₁
    linarith [hpw 0, hw 1, hw 2]
  have hp₂ : 1 - p ≠ 0 := by linarith
  -- the second moment matrix of the rest of the law, once `x` has mass `p`
  refine mem_effectiveDomain_of_combination_mem (z := (1 - p)⁻¹ • (diagMat b w - p • axialStat x))
    hp hp₁ (mem_convexHull_axialStat (fun i j ↦ ?_) (fun t ↦ ?_) ?_) ?_
  · simp [diagMat_symm i j, axialStat, mul_comm]
  · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_diagMat, axialStat,
      inner_outerSq_outerSq]
    refine mul_nonneg (inv_nonneg.2 (by linarith)) (sub_nonneg.2 ?_)
    calc p * ⟪(x : EuclideanSpace ℝ (Fin 3)), t⟫ ^ 2 ≤ p * ∑ k, ⟪b k, t⟫ ^ 2 := by
          gcongr
          have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin 3)) t
          rw [norm_sphere, one_mul] at h
          rw [sum_inner_sq]
          exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
      _ ≤ ∑ k, w k * ⟪b k, t⟫ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hpw k) (sq_nonneg _)
  · rw [← inner_idVec, real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_idVec,
      trace_diagMat, hw₁, real_inner_comm, axialStat, inner_idVec_outerSq, norm_sphere]
    field_simp
  · rw [mem_singleton_iff, smul_inv_smul₀ hp₂]
    abel

private lemma effectiveDomain_axialMeans (hρ : 1 / 3 ≤ ρ) :
    effectiveDomain axialStat (axialMeans ρ) = univ :=
  effectiveDomain_eq_univ_of_mem
    (diagMat_mem_axialMeans (b := EuclideanSpace.basisFun (Fin 3) ℝ) (w := fun _ ↦ 1 / 3)
      (fun _ ↦ by norm_num) (fun _ ↦ hρ) (by simp))
    (effectiveDomain_singleton_diagMat (fun _ ↦ by norm_num) (by simp))

private lemma inner_eq_sum_diagMat
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫) :
    ⟪l, diagMat b w⟫ = ∑ k, a k * w k := by
  simp [hl _ diagMat_symm, inner_diagMat_basis]

/-- The support function of a matrix, at eigenvalues `w` that maximize it. -/
private lemma meanSupport_axial
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫)
    (hw : ∀ k, 0 ≤ w k) (hwρ : ∀ k, w k ≤ ρ) (hw₁ : ∑ k, w k = 1)
    (hmax : ∀ m : Fin 3 → ℝ, (∀ k, 0 ≤ m k) → (∀ k, m k ≤ ρ) → ∑ k, m k = 1 →
      ∑ k, a k * m k ≤ ∑ k, a k * w k) :
    meanSupport axialStat (axialMeans ρ) l = ((⟪l, diagMat b w⟫ : ℝ) : EReal) := by
  have hmem := diagMat_mem_axialMeans (b := b) hw hwρ hw₁
  refine meanSupport_eq_inner measurable_axialStat hmem
    (mem_convexHull_axialStat diagMat_symm (nonneg_of_mem_axialMeans hmem) hmem.2.1) fun M hM ↦ ?_
  rw [inner_eq_sum_diagMat hl, hl M (symm_of_mem_axialMeans hM)]
  exact hmax _ (fun k ↦ nonneg_of_mem_axialMeans hM _) (le_of_mem_axialMeans hM)
    (sum_of_mem_axialMeans hM)

private lemma inner_axialStat
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪l, axialStat x⟫ = ∑ k, a k * ⟪b k, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by
  rw [axialStat, hl _ (outerSq_symm _)]
  simp only [inner_outerSq_outerSq, real_inner_comm]

/-- A matrix is a bet exactly when its affine e-variable is nonnegative at its eigenvectors. -/
private lemma mem_meanBets_axial (hρ : 1 / 3 ≤ ρ)
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫)
    (hσ : meanSupport axialStat (axialMeans ρ) l = (c : EReal)) :
    l ∈ meanBets axialStat (axialMeans ρ) ↔ ∀ k, c ≤ 1 + a k := by
  rw [mem_meanBets_iff_of_meanSupport_eq hσ, effectiveDomain_axialMeans hρ]
  refine ⟨fun h k ↦ ?_, fun h x _ ↦ ?_⟩
  · have := h ⟨b k, by simp⟩ (mem_univ _)
    rwa [inner_axialStat hl, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp),
      real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, one_pow, mul_one] at this
  · have h₁ := sum_inner_sq b x
    rw [norm_sphere, one_pow] at h₁
    rw [inner_axialStat hl]
    calc c = ∑ k, c * ⟪b k, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by
          rw [← Finset.mul_sum, h₁, mul_one]
      _ ≤ ∑ k, (1 + a k) * ⟪b k, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)
      _ = 1 + ∑ k, a k * ⟪b k, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by
          simp only [add_mul, Finset.sum_add_distrib, one_mul, h₁]

/-- The affine e-variable of a matrix, in its basis of eigenvectors. -/
private lemma affineEVar_axial (hρ : 1 / 3 ≤ ρ)
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫)
    (hσ : meanSupport axialStat (axialMeans ρ) l = (c : EReal))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    affineEVar axialStat (axialMeans ρ) l x =
      ENNReal.ofReal (1 + ∑ k, a k * ⟪b k, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - c) := by
  rw [affineEVar_of_meanSupport_eq (effectiveDomain_axialMeans hρ ▸ mem_univ x) hσ,
    inner_axialStat hl]

/-- A bet whose support function is attained at positive eigenvalues is maximal. -/
private lemma mem_maximalBets_axial (hl : l ∈ meanBets axialStat (axialMeans ρ))
    (hw : ∀ k, 0 < w k) (hwρ : ∀ k, w k ≤ ρ) (hw₁ : ∑ k, w k = 1)
    (hσ : meanSupport axialStat (axialMeans ρ) l = ((⟪l, diagMat b w⟫ : ℝ) : EReal)) :
    l ∈ maximalBets axialStat (axialMeans ρ) :=
  mem_maximalBets_of_meanSupport_eq_inner measurable_axialStat (convex_axialMeans ρ) hl
    (diagMat_mem_axialMeans (fun k ↦ (hw k).le) hwρ hw₁)
    (by rw [effectiveDomain_singleton_diagMat hw hw₁]; exact subset_univ _) hσ

private lemma inner_diagMat_eq_sum (M : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    ⟪diagMat b a, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫ := by
  rw [real_inner_comm, diagMat, inner_sum]
  simp only [real_inner_smul_right]

/-- The bets `β u uᵀ` are maximal, with affine e-variable `1 + β (⟪u, x⟫² - ρ)`. -/
private lemma rankOne_mem_maximalBets (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ < 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : ρ * β ≤ 1) :
    diagMat b ![β, 0, 0] ∈ maximalBets axialStat (axialMeans ρ) ∧
      ∀ x, affineEVar axialStat (axialMeans ρ) (diagMat b ![β, 0, 0]) x =
        ENNReal.ofReal (1 + β * (⟪b 0, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ)) := by
  have hl (M : EuclideanSpace ℝ (Fin 3 × Fin 3)) (_ : ∀ i j, M (i, j) = M (j, i)) :=
    inner_diagMat_eq_sum (b := b) (a := ![β, 0, 0]) M
  have hw (k : Fin 3) : 0 < ![ρ, (1 - ρ) / 2, (1 - ρ) / 2] k := by
    fin_cases k <;> simp <;> linarith
  have hwρ (k : Fin 3) : ![ρ, (1 - ρ) / 2, (1 - ρ) / 2] k ≤ ρ := by
    fin_cases k <;> simp <;> linarith
  have hw₁ : ∑ k, ![ρ, (1 - ρ) / 2, (1 - ρ) / 2] k = 1 := by
    simp [Fin.sum_univ_three]
    ring
  have hσ := meanSupport_axial hl (fun k ↦ (hw k).le) hwρ hw₁ fun m _ hm _ ↦ by
    simpa [Fin.sum_univ_three] using mul_le_mul_of_nonneg_left (hm 0) hβ
  have hσ' : meanSupport axialStat (axialMeans ρ) (diagMat b ![β, 0, 0]) =
      ((ρ * β : ℝ) : EReal) := by
    rw [hσ, inner_eq_sum_diagMat hl]
    simp [Fin.sum_univ_three, mul_comm]
  refine ⟨mem_maximalBets_axial ((mem_meanBets_axial hρ₀ hl hσ').2 fun k ↦ ?_) hw hwρ hw₁ hσ,
    fun x ↦ ?_⟩
  · fin_cases k <;> simp <;> linarith
  · rw [affineEVar_axial hρ₀ hl hσ']
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    congr 1
    ring

/-- The support function, for `ρ ≥ 1 / 2`, at a matrix with eigenvalues `a 0 ≥ a 1 ≥ a 2`. -/
private lemma meanSupport_of_half_le (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ < 1) (ha : Antitone a)
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫) :
    meanSupport axialStat (axialMeans ρ) l = ((ρ * a 0 + (1 - ρ) * a 1 : ℝ) : EReal) := by
  rw [meanSupport_axial (w := ![ρ, 1 - ρ, 0]) hl (fun k ↦ ?_) (fun k ↦ ?_)
    (by simp [Fin.sum_univ_three]) fun m hm hmρ hm₁ ↦ ?_, inner_eq_sum_diagMat hl]
  · simp [Fin.sum_univ_three, mul_comm]
  · fin_cases k <;> simp <;> linarith
  · fin_cases k <;> simp <;> linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val] at hm₁ ⊢
    have h : m 1 = 1 - m 0 - m 2 := by linarith
    rw [h]
    nlinarith [mul_nonneg (sub_nonneg.2 (hmρ 0)) (sub_nonneg.2 (ha (by decide : (0 : Fin 3) ≤ 1))),
      mul_nonneg (hm 2) (sub_nonneg.2 (ha (by decide : (1 : Fin 3) ≤ 2)))]

/-- The support function, for `ρ < 1 / 2`, at a matrix with eigenvalues `a 0 ≥ a 1 ≥ a 2`, attained
at positive eigenvalues. -/
private lemma meanSupport_of_lt_half (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ < 1 / 2) (h₀ : a 2 ≤ a 0)
    (h₁ : a 2 ≤ a 1)
    (hl : ∀ M, (∀ i j, M (i, j) = M (j, i)) → ⟪l, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫) :
    meanSupport axialStat (axialMeans ρ) l =
      ((⟪l, diagMat b ![ρ, ρ, 1 - 2 * ρ]⟫ : ℝ) : EReal) ∧
    ⟪l, diagMat b ![ρ, ρ, 1 - 2 * ρ]⟫ = ρ * a 0 + ρ * a 1 + (1 - 2 * ρ) * a 2 := by
  refine ⟨meanSupport_axial hl (fun k ↦ ?_) (fun k ↦ ?_) ?_ fun m hm hmρ hm₁ ↦ ?_, ?_⟩
  · fin_cases k <;> simp <;> linarith
  · fin_cases k <;> simp; linarith
  · simp [Fin.sum_univ_three]
    ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val] at hm₁ ⊢
    have h : m 2 = 1 - m 0 - m 1 := by linarith
    rw [h]
    nlinarith [mul_nonneg (sub_nonneg.2 (hmρ 0)) (sub_nonneg.2 h₀),
      mul_nonneg (sub_nonneg.2 (hmρ 1)) (sub_nonneg.2 h₁)]
  · rw [inner_eq_sum_diagMat hl]
    simp [Fin.sum_univ_three, mul_comm]

/-- Two orthogonal unit vectors are the first two vectors of an orthonormal basis. -/
private lemma exists_basis_eq {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = u ∧ b 1 = v := by
  have h : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![u, v, 0]) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · rcases hi with rfl | rfl
      exacts [hu, hv]
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      exacts [absurd rfl hij, huv, (real_inner_comm _ _).trans huv, absurd rfl hij]
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa using hb 0 (by simp), by simpa using hb 1 (by simp)⟩

/-- A unit vector is the first vector of an orthonormal basis. -/
private lemma exists_basis_eq_zero {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = u := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict ![u, 0, 0]) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · rcases hi with rfl
      exact hu
    · rcases hi with rfl
      rcases hj with rfl
      exact absurd rfl hij
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa using hb 0 (by simp)⟩

/-- For `ρ ≥ 1 / 2`, the maximal affine e-variables are the `1 + β (⟪u, x⟫² - ρ)`. -/
private lemma image_maximalBets_axial (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ < 1) :
    affineEVar axialStat (axialMeans ρ) '' maximalBets axialStat (axialMeans ρ) =
      {e | ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ β ∈ Icc 0 ρ⁻¹,
        e = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ENNReal.ofReal (1 + β * (⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ))} := by
  have hρ : 1 / 3 ≤ ρ := by linarith
  have hρ' : 0 < ρ := by linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨b, a, ha, hla⟩ := exists_orthonormalBasis_inner_eq l
    have hσ := meanSupport_of_half_le hρ₀ hρ₁ ha hla
    have h₀₁ := ha (by decide : (0 : Fin 3) ≤ 1)
    have h₁₂ := ha (by decide : (1 : Fin 3) ≤ 2)
    have hbet := (mem_meanBets_axial hρ hla hσ).1 hl.1 2
    have hβ : ρ * (a 0 - a 1) ≤ 1 := by linarith
    -- the bet without the negative part is maximal, and its e-variable dominates
    obtain ⟨hl', he'⟩ := rankOne_mem_maximalBets (b := b) hρ hρ₁ (sub_nonneg.2 h₀₁) hβ
    have hle : affineEVar axialStat (axialMeans ρ) l ≤ᶠ[⊤]
        affineEVar axialStat (axialMeans ρ) (diagMat b ![a 0 - a 1, 0, 0]) := by
      refine Eventually.of_forall fun x ↦ ?_
      rw [he', affineEVar_axial hρ hla hσ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ := sum_inner_sq b x
      rw [norm_sphere, one_pow] at h₁
      rw [Fin.sum_univ_three] at h₁ ⊢
      have h₂ : ⟪b 1, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 =
          1 - ⟪b 0, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 -
            ⟪b 2, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by linarith
      rw [h₂]
      nlinarith [mul_nonneg (sub_nonneg.2 h₁₂)
        (sq_nonneg ⟪b 2, (x : EuclideanSpace ℝ (Fin 3))⟫)]
    refine ⟨b 0, by simp, a 0 - a 1, ⟨sub_nonneg.2 h₀₁, ?_⟩, ?_⟩
    · rwa [← one_div, le_div_iff₀' hρ']
    · rw [← funext he']
      exact (eventuallyEq_top.1 (hl.2.eventuallyEq hl'.2.mem hle)).symm
  · rintro _ ⟨u, hu, β, ⟨hβ, hβ'⟩, rfl⟩
    obtain ⟨b, rfl⟩ := exists_basis_eq_zero (mem_sphere_zero_iff_norm.1 hu)
    rw [← one_div, le_div_iff₀' hρ'] at hβ'
    obtain ⟨h, he⟩ := rankOne_mem_maximalBets (b := b) hρ hρ₁ hβ hβ'
    exact ⟨_, h, funext he⟩

/-- For `ρ ≥ 1 / 2`, the affine e-variable `1 - ⟪v, x⟫²` is not maximal. -/
private lemma image_maximalBets_ssubset (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ < 1) :
    affineEVar axialStat (axialMeans ρ) '' maximalBets axialStat (axialMeans ρ) ⊂
      affineEVar axialStat (axialMeans ρ) '' meanBets axialStat (axialMeans ρ) := by
  have hρ : 1 / 3 ≤ ρ := by linarith
  refine (ssubset_iff_of_subset (image_mono maximalBets_subset_meanBets)).2 ?_
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hl (M : EuclideanSpace ℝ (Fin 3 × Fin 3)) (_ : ∀ i j, M (i, j) = M (j, i)) :=
    inner_diagMat_eq_sum (b := b) (a := ![0, 0, -1]) M
  have hσ : meanSupport axialStat (axialMeans ρ) (diagMat b ![0, 0, -1]) = ((0 : ℝ) : EReal) := by
    rw [meanSupport_of_half_le hρ₀ hρ₁ (fun i j hij ↦ ?_) hl]
    · simp
    · fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨_, mem_image_of_mem _ ((mem_meanBets_axial hρ hl hσ).2 fun k ↦ ?_), ?_⟩
  · fin_cases k <;> simp
  · rintro ⟨l', hl', he⟩
    -- the constant e-variable `1` is above it everywhere, and it vanishes at `b 2`
    have hone : IsEVar 1 (meanNull axialStat (axialMeans ρ)) :=
      (isExactEVar_one (S := meanNull axialStat (axialMeans ρ)) fun _ hP ↦ hP.1).toIsEVar
    have hadm := hl'.2
    rw [he] at hadm
    have hle := hadm.eventuallyLE hone (Eventually.of_forall fun x ↦ ?_)
    · have := eventually_top.1 hle ⟨b 2, by simp⟩
      rw [affineEVar_axial hρ hl hσ] at this
      simp [Fin.sum_univ_three] at this
    · rw [affineEVar_axial hρ hl hσ, Pi.one_apply, ENNReal.ofReal_le_one]
      simp [Fin.sum_univ_three, sq_nonneg]

/-- For `ρ < 1 / 2`, every bet is maximal. -/
private lemma maximalBets_axial_eq (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ < 1 / 2) :
    maximalBets axialStat (axialMeans ρ) = meanBets axialStat (axialMeans ρ) := by
  refine maximalBets_subset_meanBets.antisymm fun l hl ↦ ?_
  obtain ⟨b, a, ha, hla⟩ := exists_orthonormalBasis_inner_eq l
  refine mem_maximalBets_axial hl (fun k ↦ ?_) (fun k ↦ ?_) ?_ (meanSupport_of_lt_half hρ₀ hρ₁
    (ha (by decide : (0 : Fin 3) ≤ 2)) (ha (by decide : (1 : Fin 3) ≤ 2)) hla).1
  · fin_cases k <;> simp <;> linarith
  · fin_cases k <;> simp; linarith
  · simp [Fin.sum_univ_three]
    ring

/-- For `ρ < 1 / 2`, the affine e-variables are the
`1 + β (⟪u, x⟫² - ρ) + γ (⟪v, x⟫² - ρ)`. -/
private lemma image_meanBets_axial (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ < 1 / 2) :
    affineEVar axialStat (axialMeans ρ) '' meanBets axialStat (axialMeans ρ) =
      {e | ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ⟪u, v⟫ = 0 ∧ ∃ β γ : ℝ, 0 ≤ β ∧
          0 ≤ γ ∧ β + γ ≤ ρ⁻¹ ∧ e = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ENNReal.ofReal (1 + β * (⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ) +
              γ * (⟪v, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ))} := by
  have hρ' : 0 < ρ := by linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨b, a, ha, hla⟩ := exists_orthonormalBasis_inner_eq l
    have h₀₂ := ha (by decide : (0 : Fin 3) ≤ 2)
    have h₁₂ := ha (by decide : (1 : Fin 3) ≤ 2)
    obtain ⟨hσ, h⟩ := meanSupport_of_lt_half hρ₀ hρ₁ h₀₂ h₁₂ hla
    rw [h] at hσ
    have hbet := (mem_meanBets_axial hρ₀ hla hσ).1 hl 2
    refine ⟨b 0, by simp, b 1, by simp, b.inner_eq_zero (by decide), a 0 - a 2, a 1 - a 2,
      sub_nonneg.2 h₀₂, sub_nonneg.2 h₁₂, ?_, funext fun x ↦ ?_⟩
    · rw [← one_div, le_div_iff₀' hρ']
      linarith
    · rw [affineEVar_axial hρ₀ hla hσ]
      have h₁ := sum_inner_sq b x
      rw [norm_sphere, one_pow] at h₁
      rw [Fin.sum_univ_three] at h₁ ⊢
      have h₂ : ⟪b 2, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 =
          1 - ⟪b 0, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 -
            ⟪b 1, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by linarith
      rw [h₂]
      congr 1
      ring
  · rintro _ ⟨u, hu, v, hv, huv, β, γ, hβ, hγ, hβγ, rfl⟩
    obtain ⟨b, rfl, rfl⟩ := exists_basis_eq (mem_sphere_zero_iff_norm.1 hu)
      (mem_sphere_zero_iff_norm.1 hv) huv
    rw [← one_div, le_div_iff₀' hρ'] at hβγ
    have hl (M : EuclideanSpace ℝ (Fin 3 × Fin 3)) (_ : ∀ i j, M (i, j) = M (j, i)) :=
      inner_diagMat_eq_sum (b := b) (a := ![β, γ, 0]) M
    obtain ⟨hσ, h⟩ := meanSupport_of_lt_half hρ₀ hρ₁ (by simpa) (by simpa) hl
    rw [h] at hσ
    refine ⟨_, (mem_meanBets_axial hρ₀ hl hσ).2 fun k ↦ ?_, funext fun x ↦ ?_⟩
    · fin_cases k <;> simp <;> linarith
    · rw [affineEVar_axial hρ₀ hl hσ]
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      congr 1
      ring

end Axial

/-- **Axial concentration on the sphere** [Cle26b, §6, Appendix A]. -/
theorem example_axial {ρ : ℝ} (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ < 1) :
    let mat : EuclideanSpace ℝ (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ A (i, j)
    let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
      fun x ↦ WithLp.toLp 2 fun ij : Fin 3 × Fin 3 ↦
        (x : EuclideanSpace ℝ (Fin 3)) ij.1 * (x : EuclideanSpace ℝ (Fin 3)) ij.2
    let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
      {M | (mat M).PosSemidef ∧ (mat M).trace = 1 ∧ (ρ • 1 - mat M).PosSemidef}
    effectiveDomain Φ S = univ ∧
      (1 / 2 ≤ ρ →
        affineEVar Φ S '' maximalBets Φ S =
          {e | ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ β ∈ Icc 0 ρ⁻¹, e = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ENNReal.ofReal (1 + β * (⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ))} ∧
        affineEVar Φ S '' maximalBets Φ S ⊂ affineEVar Φ S '' meanBets Φ S) ∧
      (ρ < 1 / 2 → maximalBets Φ S = meanBets Φ S ∧
        affineEVar Φ S '' meanBets Φ S =
          {e | ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ⟪u, v⟫ = 0 ∧ ∃ β γ : ℝ, 0 ≤ β ∧
            0 ≤ γ ∧ β + γ ≤ ρ⁻¹ ∧ e = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ENNReal.ofReal
              (1 + β * (⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ) +
                γ * (⟪v, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ))}) :=
  ⟨effectiveDomain_axialMeans hρ₀,
    fun hρ ↦ ⟨image_maximalBets_axial hρ hρ₁, image_maximalBets_ssubset hρ hρ₁⟩,
    fun hρ ↦ ⟨maximalBets_axial_eq hρ₀ hρ, image_meanBets_axial hρ₀ hρ⟩⟩

end Clerico2026Sequential
