/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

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
                γ * (⟪v, (x : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - ρ))}) := by
  sorry

end Clerico2026Sequential
