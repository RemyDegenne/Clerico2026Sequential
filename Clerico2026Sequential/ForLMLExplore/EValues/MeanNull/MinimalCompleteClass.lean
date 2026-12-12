/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.Maximal
public import Clerico2026Sequential.ForLMLExplore.EValues.MeanNull.SequentialCompleteClass

/-!
# The minimal complete classes for a mean in a convex set

Let `Φ : 𝓧 → V` be a measurable statistic with values in a finite-dimensional real inner product
space and `S ⊆ V` a convex set, such that the null `ProbabilityTheory.meanNull Φ S` of a mean of
`Φ` in `S` is nonempty. The affine e-variables of the maximal bets
(`ProbabilityTheory.maximalBets`) form the minimal complete class of e-variables. On a standard
Borel space, the wealths `ProbabilityTheory.affineWealth Φ S λ` of the bets `λ` chosen measurably
from the past among the maximal ones form the minimal complete class of e-processes for the
conditional null [Cle26b, Proposition 2]. Minimal complete classes are those of the pointwise order,
everywhere and not almost surely: `Filter.IsMinimalCompleteClass ⊤`.

## Main definitions

* `ProbabilityTheory.predictableWealths Φ S Λ`: the wealths of the bets chosen measurably from the
  past in a set `Λ`.

## Main statements

* `ProbabilityTheory.isMinimalCompleteClass_affineEVar_maximalBets`: the minimal complete class of
  e-variables, the one-step half of [Cle26b, Proposition 2].
* `ProbabilityTheory.isAdmissible_affineWealth`: the wealth of maximal bets chosen measurably from
  the past is a maximal e-process [Cle26b, proof of Proposition 2].
* `ProbabilityTheory.isMinimalCompleteClass_predictableWealths`: the minimal complete class of
  e-processes for the conditional null, the sequential half of [Cle26b, Proposition 2].
* `ProbabilityTheory.isMinimalCompleteClass_predictableWealths_sequentialNull`: the same class is
  minimal complete for the sequential null of the null of a mean, which is larger.
* `ProbabilityTheory.isMinimalCompleteClass_predictableWealths_singleton`: for an equality
  constraint, all the bets are maximal [Cle26b, Corollary 1].

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V]

/-- The wealths `affineWealth Φ S λ` of the bets `λ` chosen measurably from the past in a set `Λ`
of bets: the predictable products of the affine e-variables of `Λ` [Cle26b, §§4, 5]. -/
def predictableWealths (Φ : 𝓧 → V) (S Λ : Set V) : Set (ℕ → (ℕ → 𝓧) → ℝ≥0∞) :=
  {E | ∃ l : ℕ → (ℕ → 𝓧) → V, (∀ k, Measurable[Filtration.piLT k] (l k)) ∧
    (∀ k ω, l k ω ∈ Λ) ∧ E = affineWealth Φ S l}

variable {Φ : 𝓧 → V} {S : Set V}

@[simp]
lemma mem_predictableWealths {Λ : Set V} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} :
    E ∈ predictableWealths Φ S Λ ↔ ∃ l : ℕ → (ℕ → 𝓧) → V,
      (∀ k, Measurable[Filtration.piLT k] (l k)) ∧ (∀ k ω, l k ω ∈ Λ) ∧ E = affineWealth Φ S l :=
  Iff.rfl

lemma predictableWealths_mono {Λ Λ' : Set V} (h : Λ ⊆ Λ') :
    predictableWealths Φ S Λ ⊆ predictableWealths Φ S Λ' :=
  fun _ ⟨l, hl, hlΛ, hE⟩ ↦ ⟨l, hl, fun k ω ↦ h (hlΛ k ω), hE⟩

omit [MeasurableSpace V] in
/-- The wealth is monotone in the affine e-variables of the bets. -/
lemma affineWealth_mono {l l' : ℕ → (ℕ → 𝓧) → V}
    (h : ∀ k ω, affineEVar Φ S (l k ω) ≤ affineEVar Φ S (l' k ω)) :
    affineWealth Φ S l ≤ affineWealth Φ S l' := by
  intro n ω
  by_cases hω : ∀ k < n, ω k ∈ effectiveDomain Φ S
  · rw [affineWealth_of_forall_mem hω, affineWealth_of_forall_mem hω]
    exact Finset.prod_le_prod fun k _ ↦ h k ω (ω k)
  · push Not at hω
    obtain ⟨k, hk, hkD⟩ := hω
    rw [affineWealth_of_notMem hk hkD, affineWealth_of_notMem hk hkD]

variable [FiniteDimensional ℝ V] [BorelSpace V]

/-- **The minimal complete class of e-variables for a mean in a convex set**: the affine e-variables
of the maximal bets. This is the one-step half of [Cle26b, Proposition 2]. -/
lemma isMinimalCompleteClass_affineEVar_maximalBets [MeasurableSingletonClass 𝓧]
    (hΦ : Measurable Φ) (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    IsMinimalCompleteClass ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S '' maximalBets Φ S) := by
  obtain ⟨-, J, -, hJ, -⟩ := exists_measurable_mem_maximalBets hΦ hS hne
  refine IsCompleteClass.isMinimalCompleteClass ⟨?_, fun E hE ↦ ?_⟩ ?_
  · rintro _ ⟨l, hl, rfl⟩
    exact isEVar_affineEVar hΦ hS hl.1
  · obtain ⟨l, hl, hle⟩ := (isEVar_meanNull_iff hΦ hS hE.measurable).1 hE
    exact ⟨_, ⟨J l, (hJ l hl).1, rfl⟩, Eventually.of_forall fun x ↦ (hle x).trans ((hJ l hl).2 x)⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact hl.2

variable [StandardBorelSpace 𝓧]

/-- **The wealth of maximal bets is a maximal e-process** [Cle26b, proof of Proposition 2]: if the
null of a mean in a convex set is nonempty, no e-process for the conditional null is strictly above
the wealth of bets chosen measurably from the past among the maximal ones. A dominating e-process is
below the wealth of some bets, and the two wealths agree by induction on time: where they agree and
are positive, the next affine factor of the second is above that of the first, hence equal to it. -/
lemma isAdmissible_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) {l : ℕ → (ℕ → 𝓧) → V}
    (hl : ∀ k, Measurable[Filtration.piLT k] (l k)) (hlm : ∀ k ω, l k ω ∈ maximalBets Φ S) :
    IsAdmissible ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ S)} (affineWealth Φ S l) := by
  classical
  refine isAdmissible_top_iff.2 ⟨isEProcess_affineWealth hΦ hS hl fun k ω ↦ (hlm k ω).1,
    fun F hF hlF ↦ ?_⟩
  obtain ⟨η, hη, hηm, hFη⟩ := (isEProcess_condMeanNull_iff hΦ hS hne hF.adapted).1 hF
  have hle (n : ℕ) (ω : ℕ → 𝓧) : affineWealth Φ S l n ω ≤ affineWealth Φ S η n ω :=
    (hlF n ω).trans (hFη n ω)
  suffices h : ∀ n ω, affineWealth Φ S η n ω ≤ affineWealth Φ S l n ω from
    fun n ω ↦ (hFη n ω).trans (h n ω)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro ω
    by_cases hω : ∀ k < n + 1, ω k ∈ effectiveDomain Φ S
    swap
    · push Not at hω
      obtain ⟨k, hk, hkD⟩ := hω
      rw [affineWealth_of_notMem hk hkD, affineWealth_of_notMem hk hkD]
    have hωn : ∀ k < n, ω k ∈ effectiveDomain Φ S := fun k hk ↦ hω k (by omega)
    have hw := (ih ω).antisymm (hle n ω)
    rw [affineWealth_succ hω, affineWealth_succ hω, hw]
    rcases eq_or_ne (affineWealth Φ S l n ω) 0 with h0 | h0
    · simp [h0]
    have htop : affineWealth Φ S l n ω ≠ ∞ := by
      rw [affineWealth_of_forall_mem hωn]
      exact ENNReal.prod_ne_top fun k hk ↦
        affineEVar_ne_top hΦ hS hne _ (hωn k (Finset.mem_range.1 hk))
    -- the next factors are ordered at every observation, since the past does not depend on it
    have hfac : affineEVar Φ S (l n ω) ≤ affineEVar Φ S (η n ω) := fun x ↦ by
      by_cases hx : x ∈ effectiveDomain Φ S
      swap
      · rw [affineEVar_of_notMem hx, affineEVar_of_notMem hx]
      set ω' := Function.update ω n x with hω'_def
      have hpast : ∀ k ∈ Iio n, ω' k = ω k := fun k hk ↦
        Function.update_of_ne (ne_of_lt (mem_Iio.1 hk)) _ _
      have hω' : ∀ k < n + 1, ω' k ∈ effectiveDomain Φ S := fun k hk ↦ by
        rcases eq_or_ne k n with rfl | hkn
        · simpa [hω'_def] using hx
        · rw [hpast k (mem_Iio.2 (by omega))]
          exact hω k hk
      have h := hle (n + 1) ω'
      rw [affineWealth_succ hω', affineWealth_succ hω', (hl n).dependsOn_of_piLT hpast,
        (hη n).dependsOn_of_piLT hpast,
        (adapted_affineWealth hΦ hS hl n).dependsOn_of_piLT hpast,
        (adapted_affineWealth hΦ hS hη n).dependsOn_of_piLT hpast, hw, hω'_def,
        Function.update_self] at h
      exact (ENNReal.mul_le_mul_iff_right h0 htop).1 h
    gcongr
    exact ((mem_maximalBets_iff hΦ hS).1 (hlm n ω)).2 _ (hηm n ω) hfac (ω n)

/-- **The minimal complete class of e-processes for a conditional mean in a convex set**: the
wealths of the bets chosen measurably from the past among the maximal ones. This is the sequential
half of [Cle26b, Proposition 2]. -/
lemma isMinimalCompleteClass_predictableWealths (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) :
    IsMinimalCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ S)}
      (predictableWealths Φ S (maximalBets Φ S)) := by
  obtain ⟨-, J, hJm, hJ, -⟩ := exists_measurable_mem_maximalBets hΦ hS hne
  refine IsCompleteClass.isMinimalCompleteClass ⟨?_, fun E hE ↦ ?_⟩ ?_
  · rintro _ ⟨l, hl, hlm, rfl⟩
    exact isEProcess_affineWealth hΦ hS hl fun k ω ↦ (hlm k ω).1
  · obtain ⟨l, hl, hlm, hle⟩ := (isEProcess_condMeanNull_iff hΦ hS hne hE.adapted).1 hE
    exact ⟨_, ⟨fun k ω ↦ J (l k ω), fun k ↦ hJm.comp (hl k), fun k ω ↦ (hJ _ (hlm k ω)).1, rfl⟩,
      Eventually.of_forall fun n ω ↦ (hle n ω).trans
        (affineWealth_mono (fun k ω ↦ (hJ _ (hlm k ω)).2) n ω)⟩
  · rintro _ ⟨l, hl, hlm, rfl⟩
    exact isAdmissible_affineWealth hΦ hS hne hl hlm

/-- The wealths of the bets chosen measurably from the past among the maximal ones are also the
minimal complete class of e-processes for the sequential null of the null of a mean, under which
the observations of `Φ` need not be integrable. This null contains the conditional null of
[Cle26b], so it has fewer e-processes, and the wealths are still among them. -/
lemma isMinimalCompleteClass_predictableWealths_sequentialNull (hΦ : Measurable Φ)
    (hS : Convex ℝ S) (hne : (meanNull Φ S).Nonempty) :
    IsMinimalCompleteClass ⊤ {E | IsEProcess E Filtration.piLT
        (sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT)}
      (predictableWealths Φ S (maximalBets Φ S)) := by
  have h := isMinimalCompleteClass_predictableWealths hΦ hS hne
  have hsub : {E | IsEProcess E Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT)} ⊆
      {E | IsEProcess E Filtration.piLT (condMeanNull Φ S)} := fun E hE ↦
    hE.anti_set (condMeanNull_subset_sequentialNull hΦ)
  have hmem : predictableWealths Φ S (maximalBets Φ S) ⊆ {E | IsEProcess E Filtration.piLT
      (sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT)} := by
    rintro _ ⟨l, hl, hlm, rfl⟩
    exact isEProcess_affineWealth_sequentialNull hΦ hS hl fun k ω ↦ (hlm k ω).1
  exact IsCompleteClass.isMinimalCompleteClass
    ⟨hmem, fun E hE ↦ h.exists_eventuallyLE E (hsub hE)⟩
    fun E hE ↦ ⟨hmem hE, fun F hF ↦ (h.isAdmissible hE).eventuallyLE (hsub hF)⟩

/-- **Equality constraints** [Cle26b, Corollary 1]: if the null of a mean equal to `m` is nonempty,
the wealths of all the bets chosen measurably from the past form the minimal complete class of
e-processes for the conditional null. -/
lemma isMinimalCompleteClass_predictableWealths_singleton (hΦ : Measurable Φ) {m : V}
    (hne : (meanNull Φ {m}).Nonempty) :
    IsMinimalCompleteClass ⊤ {E | IsEProcess E Filtration.piLT (condMeanNull Φ {m})}
      (predictableWealths Φ {m} (meanBets Φ {m})) :=
  maximalBets_singleton hΦ hne ▸
    isMinimalCompleteClass_predictableWealths hΦ (convex_singleton m) hne

end ProbabilityTheory
