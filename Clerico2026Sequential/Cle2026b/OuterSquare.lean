/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Outer squares as vectors

The last two examples of §6 of [Cle26b] have matrix-valued statistics built from `x ↦ x xᵀ`, with
the trace inner product on matrices. Here a matrix is the vector of its entries, in
`EuclideanSpace ℝ (ι × ι)`, whose inner product is the trace inner product. This file defines the
vector `outerSq x` of the entries of `x xᵀ` and gives the linear algebra that both examples use: the
quadratic form of a matrix `A` is `x ↦ ⟪A, outerSq x⟫`, a matrix is positive semidefinite exactly
when it is symmetric with a nonnegative quadratic form, and the spectral theorem writes the
symmetric part of a matrix as a combination of outer squares of an orthonormal basis.

## Main definitions

* `Clerico2026Sequential.outerSq x`: the matrix `x xᵀ`, as a vector.
* `Clerico2026Sequential.idVec`: the identity matrix, as a vector.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Clerico2026Sequential

variable {ι : Type*} {n : ℕ}

/-- The outer square `x xᵀ` of a vector `x`, as the vector of its entries `x i * x j`. -/
noncomputable def outerSq (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 fun ij : ι × ι ↦ x ij.1 * x ij.2

@[simp]
lemma outerSq_apply (x : EuclideanSpace ℝ ι) (ij : ι × ι) : outerSq x ij = x ij.1 * x ij.2 :=
  rfl

lemma outerSq_symm (x : EuclideanSpace ℝ ι) (i j : ι) : outerSq x (i, j) = outerSq x (j, i) :=
  mul_comm _ _

lemma outerSq_smul (c : ℝ) (x : EuclideanSpace ℝ ι) : outerSq (c • x) = c ^ 2 • outerSq x := by
  ext ij
  simp only [outerSq_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
lemma outerSq_neg (x : EuclideanSpace ℝ ι) : outerSq (-x) = outerSq x := by
  ext ij
  simp

lemma measurable_outerSq : Measurable (outerSq (ι := ι)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun ij ↦ by fun_prop)

/-- A combination of positive semidefinite matrices is positive semidefinite. -/
lemma convex_setOf_posSemidef :
    Convex ℝ {M : EuclideanSpace ℝ (ι × ι) | (Matrix.of fun i j ↦ M (i, j)).PosSemidef} :=
  fun _ hM _ hN _ _ ha hb _ ↦ (hM.smul ha).add (hN.smul hb)

/-- The matrices at most `ρ` times the identity form a convex set. -/
lemma convex_setOf_smul_one_sub_posSemidef [DecidableEq ι] (ρ : ℝ) :
    Convex ℝ {M : EuclideanSpace ℝ (ι × ι) |
      (ρ • 1 - Matrix.of fun i j ↦ M (i, j)).PosSemidef} := by
  intro M hM N hN a b ha hb hab
  have := (hM.smul ha).add (hN.smul hb)
  rw [mem_ofPred_eq]
  convert this using 1
  ext i j
  obtain rfl : b = 1 - a := by linarith
  simp
  ring

variable [Fintype ι]

/-- The quadratic form of a matrix is its inner product with the outer squares. -/
lemma inner_outerSq (A : EuclideanSpace ℝ (ι × ι)) (x : EuclideanSpace ℝ ι) :
    ⟪A, outerSq x⟫ = ∑ i, ∑ j, A (i, j) * x i * x j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, outerSq_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The inner product of two outer squares is the square of the inner product. -/
lemma inner_outerSq_outerSq (x y : EuclideanSpace ℝ ι) : ⟪outerSq x, outerSq y⟫ = ⟪x, y⟫ ^ 2 := by
  rw [inner_outerSq, sq, PiLp.inner_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [outerSq_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- A matrix is positive semidefinite exactly when it is symmetric and its quadratic form is
nonnegative. -/
lemma posSemidef_iff_inner_outerSq (M : EuclideanSpace ℝ (ι × ι)) :
    (Matrix.of fun i j ↦ M (i, j)).PosSemidef ↔
      (∀ i j, M (i, j) = M (j, i)) ∧ ∀ x, 0 ≤ ⟪M, outerSq x⟫ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr ⟨fun h i j ↦ by simpa using (h.apply i j).symm, fun h ↦ ?_⟩
    ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · exact Matrix.IsHermitian.ext fun i j ↦ by simpa using h j i
  · convert h x.ofLp using 1
    rw [inner_outerSq]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · convert h (WithLp.toLp 2 x) using 1
    rw [inner_outerSq]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section Identity

variable [DecidableEq ι]

variable (ι) in
/-- The identity matrix, as the vector of its entries. -/
noncomputable def idVec : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 fun ij : ι × ι ↦ if ij.1 = ij.2 then 1 else 0

omit [Fintype ι] in
@[simp]
lemma idVec_apply (ij : ι × ι) : idVec ι ij = if ij.1 = ij.2 then 1 else 0 :=
  rfl

/-- The quadratic form of the identity is the square of the norm. -/
lemma inner_idVec_outerSq (x : EuclideanSpace ℝ ι) : ⟪idVec ι, outerSq x⟫ = ‖x‖ ^ 2 := by
  rw [inner_outerSq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

/-- The inner product with the identity is the trace. -/
lemma inner_idVec (M : EuclideanSpace ℝ (ι × ι)) :
    ⟪M, idVec ι⟫ = (Matrix.of fun i j ↦ M (i, j)).trace := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]

/-- A symmetric matrix is at most `ρ` times the identity exactly when its quadratic form is at
most `ρ ‖x‖²`. -/
lemma smul_one_sub_posSemidef_iff {M : EuclideanSpace ℝ (ι × ι)}
    (hM : ∀ i j, M (i, j) = M (j, i)) (ρ : ℝ) :
    (ρ • 1 - Matrix.of fun i j ↦ M (i, j)).PosSemidef ↔
      ∀ x, ⟪M, outerSq x⟫ ≤ ρ * ‖x‖ ^ 2 := by
  have h : ρ • 1 - Matrix.of (fun i j ↦ M (i, j)) =
      Matrix.of fun i j ↦ (ρ • idVec ι - M) (i, j) := by
    ext i j
    simp [Matrix.one_apply]
  rw [h, posSemidef_iff_inner_outerSq]
  simp only [inner_sub_left, real_inner_smul_left, inner_idVec_outerSq, sub_nonneg]
  exact and_iff_right fun i j ↦ by simp [hM i j, eq_comm]

end Identity

/-- For an orthonormal basis `b`, the outer squares of its vectors add up to the identity. -/
lemma sum_outerSq_orthonormalBasis_apply [DecidableEq ι] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    ∑ k, b k i * b k j = if i = j then 1 else 0 := by
  have h := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
    conj_trivial, PiLp.single_apply] at h
  simpa [eq_comm] using h

/-- The trace of a matrix is the sum of its quadratic form over an orthonormal basis. -/
lemma trace_eq_sum_inner_outerSq {κ : Type*} [Fintype κ] (M : EuclideanSpace ℝ (ι × ι))
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) :
    (Matrix.of fun i j ↦ M (i, j)).trace = ∑ k, ⟪M, outerSq (b k)⟫ := by
  classical
  simp only [inner_outerSq]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := κ), mul_assoc, ← Finset.mul_sum,
    sum_outerSq_orthonormalBasis_apply]
  simp [Matrix.trace]

/-- **The spectral theorem for the symmetric part of a matrix**: the symmetric part is a combination
of the outer squares of an orthonormal basis, with nonincreasing coefficients. -/
lemma exists_orthonormalBasis_symm_eq (A : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ), Antitone a ∧
      ∀ i j, (A (i, j) + A (j, i)) / 2 = ∑ k, a k * (b k i * b k j) := by
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (A (i, j) + A (j, i)) / 2 with hB_def
  have hB : B.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by simp [hB_def, add_comm]
  have hT : (Matrix.toEuclideanLin B).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hB
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.eigenvalues_antitone hn, fun i j ↦ ?_⟩
  have h := (hT.eigenvectorBasis hn).sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ))
    (Matrix.toEuclideanLin B (EuclideanSpace.single j 1))
  have h₁ : ⟪EuclideanSpace.single i (1 : ℝ), Matrix.toEuclideanLin B (EuclideanSpace.single j 1)⟫ =
      (A (i, j) + A (j, i)) / 2 := by
    simp [Matrix.toLpLin_apply, hB_def, EuclideanSpace.inner_single_left, Function.swap]
  rw [← h₁, ← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hT, hT.apply_eigenvectorBasis hn k, inner_smul_left]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
    conj_trivial, RCLike.ofReal_real_eq_id, id]
  ring

/-- The linear functional of a matrix, on symmetric matrices, is a combination of the quadratic
forms at an orthonormal basis, with nonincreasing coefficients. -/
lemma exists_orthonormalBasis_inner_eq (A : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ), Antitone a ∧
      ∀ M : EuclideanSpace ℝ (Fin n × Fin n), (∀ i j, M (i, j) = M (j, i)) →
        ⟪A, M⟫ = ∑ k, a k * ⟪M, outerSq (b k)⟫ := by
  obtain ⟨b, a, ha, h⟩ := exists_orthonormalBasis_symm_eq A
  refine ⟨b, a, ha, fun M hM ↦ ?_⟩
  have h₁ : ⟪A, M⟫ = ∑ i, ∑ j, (A (i, j) + A (j, i)) / 2 * M (i, j) := by
    have h₂ : ∑ i, ∑ j, A (j, i) * M (i, j) = ∑ i, ∑ j, A (i, j) * M (i, j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM]
    have h₃ : ⟪A, M⟫ = ∑ i, ∑ j, A (i, j) * M (i, j) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
        mul_comm]
    simp only [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div, h₂,
      h₃]
    ring
  simp only [h₁, h, inner_outerSq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin n) (s := Finset.univ (α := Fin n)) (t := Finset.univ)
    (f := fun k i ↦ ∑ j, a k * (M (i, j) * (b k) i * (b k) j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The inner product of two matrices with nonnegative quadratic forms is nonnegative, if one of
them is symmetric. -/
lemma inner_nonneg_of_forall_inner_outerSq_nonneg {A M : EuclideanSpace ℝ (Fin n × Fin n)}
    (hA : ∀ x, 0 ≤ ⟪A, outerSq x⟫) (hM : ∀ i j, M (i, j) = M (j, i))
    (hM₀ : ∀ x, 0 ≤ ⟪M, outerSq x⟫) : 0 ≤ ⟪A, M⟫ := by
  obtain ⟨b, a, -, h⟩ := exists_orthonormalBasis_inner_eq A
  rw [h M hM]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hM₀ _)
  have := hA (b k)
  rw [h _ (outerSq_symm (b k))] at this
  simpa [inner_outerSq_outerSq, OrthonormalBasis.inner_eq_ite] using this

/-- A symmetric matrix is a combination of the outer squares of an orthonormal basis, whose
coefficients are the values of its quadratic form. -/
lemma exists_orthonormalBasis_eq_sum_smul {M : EuclideanSpace ℝ (Fin n × Fin n)}
    (hM : ∀ i j, M (i, j) = M (j, i)) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      M = ∑ k, ⟪M, outerSq (b k)⟫ • outerSq (b k) := by
  obtain ⟨b, a, -, h⟩ := exists_orthonormalBasis_symm_eq M
  have hMa : M = ∑ k, a k • outerSq (b k) := by
    ext ⟨i, j⟩
    have := h i j
    rw [← hM i j, add_self_div_two] at this
    simp [this, WithLp.ofLp_sum]
  have ha (k : Fin n) : ⟪M, outerSq (b k)⟫ = a k := by
    conv_lhs => rw [hMa]
    simp only [sum_inner, real_inner_smul_left, inner_outerSq_outerSq,
      OrthonormalBasis.inner_eq_ite]
    simp
  exact ⟨b, by simpa only [ha] using hMa⟩

end Clerico2026Sequential
