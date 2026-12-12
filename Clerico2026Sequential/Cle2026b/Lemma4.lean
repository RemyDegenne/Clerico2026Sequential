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

The proof follows the paper's. A finitely supported law of the null of a mean, for the first
observation, is grafted onto the laws `Q` of the observations that follow: the law obtained is a
member of the conditional null, and the stopping times `τ` after each first observation make one
bounded stopping time. The supremum over `Q` and `τ` of the means above is then a function of `x`
whose mean is at most `1` under every finitely supported member of the null of a mean, and the
one-step domination `ProbabilityTheory.exists_mem_meanBets_le_affineEVar` gives the bet.

## Main statements

* `Clerico2026Sequential.map_prepend_mem_continuationNull`: prepending an observation to a member of
  a sequential null.
* `Clerico2026Sequential.exists_isStoppingTime_prepend`: the grafted stopping time.
* `Clerico2026Sequential.sum_smul_map_prepend_mem_condMeanNull`: the grafted law is in the
  conditional null.
* `Clerico2026Sequential.exists_mem_meanBets_lintegral_stoppedValue_prepend_le`: the domination,
  with no assumption on the null.
* `Clerico2026Sequential.lemma_4`: the statement of the paper.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2026Sequential

section Prepend

variable {𝓧 : Type*}

/-- The sequence that starts with `x` and goes on with `ω`. -/
def prepend (x : 𝓧) (ω : ℕ → 𝓧) : ℕ → 𝓧 :=
  fun n ↦ if n = 0 then x else ω (n - 1)

@[simp]
lemma prepend_zero (x : 𝓧) (ω : ℕ → 𝓧) : prepend x ω 0 = x := by
  simp [prepend]

@[simp]
lemma prepend_succ (x : 𝓧) (ω : ℕ → 𝓧) (n : ℕ) : prepend x ω (n + 1) = ω n := by
  simp [prepend]

variable [MeasurableSpace 𝓧]

/-- Prepending an observation to the past before round `n` gives a past before round `n + 1`. -/
lemma measurable_prepend_piLT (x : 𝓧) (n : ℕ) :
    Measurable[Filtration.piLT n, Filtration.piLT (n + 1)] (prepend x) := by
  rw [Filtration.piLT_apply (n + 1)]
  refine Measurable.of_comap_le ?_
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
  cases j with
  | zero => simp [Function.comp_def]
  | succ j =>
    simpa [Function.comp_def] using
      Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ 𝓧) (Nat.lt_of_succ_lt_succ hj)

/-- The observations after the first one, before round `n + 1`, are measurable for the past. -/
lemma measurable_tail_piLT (n : ℕ) :
    Measurable[Filtration.piLT (n + 1), Filtration.piLT n] fun (ω : ℕ → 𝓧) k ↦ ω (k + 1) := by
  rw [Filtration.piLT_apply n]
  refine Measurable.of_comap_le ?_
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun j hj ↦ Measurable.comap_le
    (Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ 𝓧) (Nat.succ_lt_succ hj))

@[fun_prop]
lemma measurable_prepend (x : 𝓧) : Measurable (prepend x) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n => simpa using measurable_pi_apply n

/-- **Prepending an observation.** If under `Q` every observation has a conditional distribution
given the past in `H`, then the law of the sequence that starts with `x` and goes on as under `Q`
continues, with conditional distributions in `H`, a history of length `1` equal to `x`
[Cle26b, proof of Lemma 4]. -/
lemma map_prepend_mem_continuationNull [MeasurableSingletonClass 𝓧] {H : Set (Measure 𝓧)}
    {Q : Measure (ℕ → 𝓧)}
    (hQ : Q ∈ sequentialNull (fun _ _ ↦ H) (fun k ω ↦ ω k) Filtration.piLT) (x : 𝓧)
    {ω₀ : ℕ → 𝓧} (hω₀ : ω₀ 0 = x) : Q.map (prepend x) ∈ continuationNull H 1 ω₀ := by
  have := isProbabilityMeasure_of_mem_sequentialNull hQ
  have h0 : ∀ᵐ ω ∂Q.map (prepend x), ω 0 = x :=
    (ae_map_iff (measurable_prepend x).aemeasurable
      (measurable_pi_apply 0 (measurableSet_singleton x))).2 (ae_of_all _ fun ω ↦ by simp)
  refine ⟨mem_sequentialNull_iff.2 ⟨inferInstance, fun k ↦ ?_⟩,
    h0.mono fun ω hω i hi ↦ by rw [Nat.lt_one_iff.1 hi, hω, hω₀]⟩
  have hm := (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le k
  have hX : AEMeasurable (fun ω : ℕ → 𝓧 ↦ ω k) (Q.map (prepend x)) :=
    (measurable_pi_apply k).aemeasurable
  cases k with
  | zero =>
    refine ⟨@Kernel.const _ _ (Filtration.piLT 0) _ (Measure.dirac x),
      (hasCondDistrib_id_iff_hasCondLaw hm hX).2 ⟨fun g hg ↦ ?_⟩,
      Eventually.of_forall fun _ h ↦ absurd h (by omega)⟩
    simp only [Kernel.const_apply, lintegral_dirac]
    exact lintegral_congr_ae (h0.mono fun ω hω ↦ by dsimp only; rw [hω])
  | succ j =>
    obtain ⟨κ, hκ, hκH⟩ := exists_hasCondDistrib_of_mem_sequentialNull hQ j
    have := hκ.isSFiniteKernel
    let κ' : Kernel[Filtration.piLT (j + 1)] (ℕ → 𝓧) 𝓧 :=
      @Kernel.comap _ _ (Filtration.piLT j) _ _ (Filtration.piLT (j + 1)) κ _
        (measurable_tail_piLT j)
    have hκ' (ω : ℕ → 𝓧) : κ' (prepend x ω) = κ ω := by
      rw [Kernel.comap_apply]
      simp
    have : IsSFiniteKernel κ' := Kernel.IsSFiniteKernel.comap _ _
    refine ⟨κ', (hasCondDistrib_id_iff_hasCondLaw hm hX).2 ⟨fun g hg ↦ ?_⟩, ?_⟩
    · have hg₁ : Measurable fun ω : ℕ → 𝓧 ↦ g ω (ω (j + 1)) :=
        (hg.mono (sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl) le_rfl).comp
          (measurable_id.prodMk (measurable_pi_apply (j + 1)))
      have hg₂ : Measurable fun ω : ℕ → 𝓧 ↦ ∫⁻ y, g ω y ∂κ' ω :=
        (Measurable.lintegral_kernel_prod_right' hg).mono hm le_rfl
      rw [lintegral_map hg₁ (measurable_prepend x), lintegral_map hg₂ (measurable_prepend x)]
      simp only [prepend_succ, hκ']
      exact hκ.hasCondLaw.lintegral_comp (fun ω y ↦ g (prepend x ω) y) (hg.comp
        (((measurable_prepend_piLT x j).comp measurable_fst).prodMk measurable_snd))
    · have htail : Measurable fun (ω : ℕ → 𝓧) k ↦ ω (k + 1) := by fun_prop
      have hQt : (Q.map (prepend x)).map (fun ω k ↦ ω (k + 1)) = Q := by
        rw [Measure.map_map htail (measurable_prepend x)]
        simp [Function.comp_def]
      rw [← hQt] at hκH
      exact (ae_of_ae_map htail.aemeasurable hκH).mono fun ω hω _ ↦ hω

end Prepend

section Graft

variable {𝓧 : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]

/-- **Grafted stopping times** [Cle26b, proof of Lemma 4]: bounded stopping times `τ y`, for the
`y` in a finite set, give a bounded stopping time that, after a first observation `y`, stops one
round after `τ y` does on the observations that follow. -/
lemma exists_isStoppingTime_prepend {t : Finset 𝓧} {τ : 𝓧 → (ℕ → 𝓧) → WithTop ℕ} {N : 𝓧 → ℕ}
    (hτ : ∀ y ∈ t, IsStoppingTime Filtration.piLT (τ y)) (hN : ∀ y ∈ t, ∀ ω, τ y ω ≤ N y) :
    ∃ σ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime Filtration.piLT σ ∧
      (∃ M : ℕ, ∀ ω, σ ω ≤ M) ∧
      ∀ y ∈ t, ∀ ω, σ (prepend y ω) = (((τ y ω).untopA + 1 : ℕ) : WithTop ℕ) := by
  classical
  have hle (y : 𝓧) (hy : y ∈ t) (ω : ℕ → 𝓧) (i : ℕ) : (τ y ω).untopA ≤ i ↔ τ y ω ≤ i :=
    WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.natCast_ne_top _) (hN y hy ω))
  refine ⟨fun ω ↦ if ω 0 ∈ t then
    (((τ (ω 0) fun k ↦ ω (k + 1)).untopA + 1 : ℕ) : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ),
    fun i ↦ ?_, ⟨t.sup N + 1, fun ω ↦ ?_⟩, fun y hy ω ↦ by simp [hy]⟩
  · have heq : {ω : ℕ → 𝓧 | (if ω 0 ∈ t then
        (((τ (ω 0) fun k ↦ ω (k + 1)).untopA + 1 : ℕ) : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)) ≤
          (i : WithTop ℕ)} =
        {ω | (if ω 0 ∈ t then (τ (ω 0) fun k ↦ ω (k + 1)).untopA + 1 else 1) ≤ i} := by
      ext ω
      simp only [mem_ofPred_eq]
      split_ifs <;> exact Nat.cast_le
    refine (congrArg (MeasurableSet[Filtration.piLT i]) heq).mpr ?_
    cases i with
    | zero =>
      have heq : {ω : ℕ → 𝓧 |
          (if ω 0 ∈ t then (τ (ω 0) fun k ↦ ω (k + 1)).untopA + 1 else 1) ≤ 0} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
        simp only [mem_ofPred_eq] at hω
        split_ifs at hω <;> omega
      rw [heq]
      exact @MeasurableSet.empty _ (Filtration.piLT 0)
    | succ i =>
      have heq : {ω : ℕ → 𝓧 |
            (if ω 0 ∈ t then (τ (ω 0) fun k ↦ ω (k + 1)).untopA + 1 else 1) ≤ i + 1} =
          {ω | ω 0 ∈ t}ᶜ ∪ ⋃ y ∈ t, {ω | ω 0 = y} ∩
            (fun (ω : ℕ → 𝓧) k ↦ ω (k + 1)) ⁻¹' {ω | τ y ω ≤ i} := by
        ext ω
        by_cases h : ω 0 ∈ t
        · simp [h, hle]
        · simp [h]
      have h0 : Measurable[Filtration.piLT (i + 1)] fun ω : ℕ → 𝓧 ↦ ω 0 :=
        Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ 𝓧) i.succ_pos
      refine (congrArg (MeasurableSet[Filtration.piLT (i + 1)]) heq).mpr ?_
      exact (h0 t.measurableSet).compl.union (t.measurableSet_biUnion fun y hy ↦
        (h0 (measurableSet_singleton y)).inter (measurable_tail_piLT i (hτ y hy i)))
  · dsimp only
    split_ifs with h
    · exact Nat.cast_le.2 (Nat.succ_le_succ (((hle _ h _ _).2 (hN _ h _)).trans
        (Finset.le_sup (f := N) h)))
    · exact Nat.cast_le.2 (Nat.le_add_left 1 _)

end Graft

section Domination

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Φ : 𝓧 → V} {S : Set V}

/-- **Grafting a first step onto members of the conditional null** [Cle26b, proof of Lemma 4]: draw
a first observation from a finitely supported law `∑ y ∈ t, p y • δ y` of the null of a mean, and
go on as under `Q y` after the observation `y`. If every `Q y` is in the conditional null, so is the
law of the sequence. -/
lemma sum_smul_map_prepend_mem_condMeanNull (hΦ : Measurable Φ) {t : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}
    (hP : ∑ y ∈ t, p y • Measure.dirac y ∈ meanNull Φ S) {Q : 𝓧 → Measure (ℕ → 𝓧)}
    (hQ : ∀ y ∈ t, Q y ∈ condMeanNull Φ S) :
    ∑ y ∈ t, p y • (Q y).map (prepend y) ∈ condMeanNull Φ S := by
  have hp : ∑ y ∈ t, p y = 1 := by simpa using hP.1.measure_univ
  obtain ⟨y₀, hy₀⟩ : t.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.1 h] at hp
  have hmem := sum_smul_mem_continuationNull (n := 0) (ω := fun _ ↦ y₀) hP hp
    (Q := fun y ↦ (Q y).map (prepend y)) fun y hy ↦
      map_prepend_mem_continuationNull (condMeanNull_subset_sequentialNull hΦ (hQ y hy)) y (by simp)
  rw [continuationNull_zero] at hmem
  refine mem_condMeanNull_of_mem_sequentialNull hΦ hmem fun k ↦
    integrable_finsetSum_measure.2 fun y hy ↦ Integrable.smul_measure ?_
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hp ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hy))
  have := (hQ y hy).1
  refine (integrable_map_measure (hΦ.comp (measurable_pi_apply k)).aestronglyMeasurable
    (measurable_prepend y).aemeasurable).2 ?_
  cases k with
  | zero => simp [Function.comp_def]
  | succ k => simpa [Function.comp_def] using ((hQ y hy).2 k).1

/-- **One-step domination** [Cle26b, Lemma 4], with no assumption on the null: for an e-process `E`
for the conditional null, some bet `λ` has `e_λ(x)` above the mean, under every member of the
conditional null, of the process `s ↦ E (s + 1) (x, ·)` at every bounded stopping time. -/
lemma exists_mem_meanBets_lintegral_stoppedValue_prepend_le (hΦ : Measurable Φ) (hS : Convex ℝ S)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : IsEProcess E Filtration.piLT (condMeanNull Φ S)) :
    ∃ l ∈ meanBets Φ S, ∀ Q ∈ condMeanNull Φ S, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime Filtration.piLT τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) → ∀ x : 𝓧,
        ∫⁻ ω, stoppedValue (fun s ω' ↦ E (s + 1) (prepend x ω')) τ ω ∂Q ≤
          affineEVar Φ S l x := by
  classical
  -- the members of the conditional null with their bounded stopping times, and the means there
  let I := {q : Measure (ℕ → 𝓧) × ((ℕ → 𝓧) → WithTop ℕ) // q.1 ∈ condMeanNull Φ S ∧
    IsStoppingTime Filtration.piLT q.2 ∧ ∃ N : ℕ, ∀ ω, q.2 ω ≤ N}
  let val : 𝓧 → I → ℝ≥0∞ := fun x q ↦
    ∫⁻ ω, stoppedValue (fun s ω' ↦ E (s + 1) (prepend x ω')) q.val.2 ω ∂q.val.1
  have key : ∀ μ ∈ meanNull Φ S, (∃ t : Finset 𝓧, μ (↑t)ᶜ = 0) →
      ∫⁻ x, ⨆ q, val x q ∂μ ≤ 1 := by
    rintro μ hμ ⟨t, ht⟩
    have hμt := eq_sum_smul_dirac_of_measure_compl_eq_zero ht
    rw [hμt] at hμ ⊢
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    -- exchange the finite sum and the suprema: one member and one stopping time for each point
    have hW (y : 𝓧) : μ {y} * ⨆ q, val y q = ⨆ g : 𝓧 → I, μ {y} * val y (g y) := by
      rw [ENNReal.mul_iSup]
      exact le_antisymm (iSup_le fun q ↦ le_iSup_of_le (fun _ ↦ q) le_rfl)
        (iSup_le fun g ↦ le_iSup_of_le (g y) le_rfl)
    simp_rw [hW]
    rw [ENNReal.finsetSum_iSup fun g₁ g₂ ↦ ⟨fun y ↦ if val y (g₁ y) ≤ val y (g₂ y) then g₂ y
      else g₁ y, fun y ↦ by
        dsimp only
        split_ifs with h
        · exact ⟨by gcongr, le_rfl⟩
        · exact ⟨le_rfl, by gcongr; exact le_of_not_ge h⟩⟩]
    refine iSup_le fun g ↦ ?_
    -- graft the first step onto the chosen members, and the chosen stopping times
    choose N hN using fun y ↦ (g y).property.2.2
    obtain ⟨σ, hσ, ⟨M, hM⟩, hσy⟩ := exists_isStoppingTime_prepend (t := t)
      (τ := fun y ↦ (g y).val.2) (fun y _ ↦ (g y).property.2.1) fun y _ ↦ hN y
    have hmem := sum_smul_map_prepend_mem_condMeanNull hΦ hμ (Q := fun y ↦ (g y).val.1)
      fun y _ ↦ (g y).property.1
    have hEσ := hE.isEVar_stoppedValue_of_le hσ hM
    refine le_of_eq_of_le ?_ (hEσ.lintegral_le_one hmem)
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [lintegral_map hEσ.measurable (measurable_prepend y)]
    simp only [stoppedValue, hσy y hy, val]
    rfl
  obtain ⟨l, hl, hle⟩ := exists_mem_meanBets_le_affineEVar hS key
  exact ⟨l, hl, fun Q hQ τ hτ hN x ↦ (le_iSup (val x) ⟨(Q, τ), hQ, hτ, hN⟩).trans (hle x)⟩

-- `hne` and `hD` are the paper's hypotheses: the statement keeps them, the proof does not use them
set_option linter.unusedVariables false in
/-- **One-step domination** [Cle26b, Lemma 4]. The proof does not use the paper's assumptions that
the null is nonempty and that the effective domain is the whole space:
`Clerico2026Sequential.exists_mem_meanBets_lintegral_stoppedValue_prepend_le` drops them. -/
@[nolint unusedArguments]
theorem lemma_4 (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty)
    (hD : effectiveDomain Φ S = univ) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E Filtration.piLT (condMeanNull Φ S)) :
    ∃ l ∈ meanBets Φ S, ∀ Q ∈ condMeanNull Φ S, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime Filtration.piLT τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) → ∀ x : 𝓧,
        ∫⁻ ω, stoppedValue (fun s ω' ↦ E (s + 1) fun n ↦ if n = 0 then x else ω' (n - 1)) τ ω ∂Q ≤
          affineEVar Φ S l x :=
  exists_mem_meanBets_lintegral_stoppedValue_prepend_le hΦ hS hE

end Domination

end Clerico2026Sequential
