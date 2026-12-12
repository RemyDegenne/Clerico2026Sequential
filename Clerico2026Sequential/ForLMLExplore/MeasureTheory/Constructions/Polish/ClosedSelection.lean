/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable selection from a closed relation

Let `Z` be a topological space whose open sets are measurable, `W` a σ-compact Polish space and
`F ⊆ Z × W` a closed set. The projection of `F` on `Z` is measurable, as a countable union of closed
sets, and `F` has a measurable selection over it: a measurable `f : Z → W` with `(z, f z) ∈ F` for
every `z` in the projection.

This is an elementary case of the Arsenin–Kunugui theorem on Borel sets with σ-compact sections
(Theorem 18.18 of [Kec95]), enough when the relation is made of closed conditions. Conditions that
depend on a parameter `a : A` through a Borel map `z : A → Z`, and are closed in `(z a, w)`, are
covered by composing the selection with `z`.

## Main statements

* `IsClosed.isClosed_setOf_inter_nonempty`: the parameters whose section meets a fixed compact set
  form a closed set.
* `IsClosed.measurableSet_setOf_inter_nonempty`: the parameters whose section meets a fixed open set
  form a measurable set.
* `IsClosed.measurableSet_setOf_exists`: the projection of `F` on `Z` is measurable.
* `IsClosed.exists_measurable_forall_mem`: the measurable selection.

## Implementation notes

The selection is the Kuratowski–Ryll-Nardzewski theorem (Theorem 12.13 of [Kec95]), Tau Ceti's
`TauCeti.exists_measurable_forall_mem`. Its `Continuous.exists_measurable_isMinOn` is the case where
`F` is the set of the minimizers of a jointly continuous function.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995.
-/

@[expose] public section

open Set MeasureTheory

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {F : Set (Z × W)}

/-- For a closed relation `F ⊆ Z × W` and a compact `K ⊆ W`, the `z` whose section `F_z` meets `K`
form a closed set. -/
lemma IsClosed.isClosed_setOf_inter_nonempty (hF : IsClosed F) {K : Set W} (hK : IsCompact K) :
    IsClosed {z | {w | (z, w) ∈ F ∧ w ∈ K}.Nonempty} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hclosed : IsClosed {q : Z × K | (q.1, (q.2 : W)) ∈ F} :=
    hF.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hclosed using 1
  ext z
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right,
    Subtype.exists, exists_prop]
  exact ⟨fun ⟨w, hw, hwK⟩ ↦ ⟨w, hwK, hw⟩, fun ⟨w, hwK, hw⟩ ↦ ⟨w, hw, hwK⟩⟩

variable [MeasurableSpace Z] [OpensMeasurableSpace Z] [SigmaCompactSpace W]

/-- For a closed relation `F ⊆ Z × W`, with `W` a σ-compact metrizable space, and an open `U ⊆ W`,
the `z` whose section `F_z` meets `U` form a measurable set: `U` is a countable union of compact
sets. -/
lemma IsClosed.measurableSet_setOf_inter_nonempty [TopologicalSpace.PseudoMetrizableSpace W]
    (hF : IsClosed F) {U : Set W} (hU : IsOpen U) :
    MeasurableSet {z | {w | (z, w) ∈ F ∧ w ∈ U}.Nonempty} := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric W
  obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  have hKU : {z | {w | (z, w) ∈ F ∧ w ∈ U}.Nonempty} =
      ⋃ n, ⋃ m, {z | {w | (z, w) ∈ F ∧ w ∈ C n ∩ compactCovering W m}.Nonempty} := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hwU⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU.symm ▸ hwU)
      obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_compactCovering W).symm ▸ mem_univ w)
      exact ⟨n, m, w, hw, hn, hm⟩
    · rintro ⟨n, m, w, hw, hwn, -⟩
      exact ⟨w, hw, hCU ▸ mem_iUnion.2 ⟨n, hwn⟩⟩
  rw [hKU]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
    (hF.isClosed_setOf_inter_nonempty
      ((isCompact_compactCovering W m).inter_left (hCc n))).measurableSet

/-- The projection on `Z` of a closed relation `F ⊆ Z × W`, with `W` a σ-compact space, is
measurable. -/
lemma IsClosed.measurableSet_setOf_exists (hF : IsClosed F) :
    MeasurableSet {z | ∃ w, (z, w) ∈ F} := by
  have h : {z | ∃ w, (z, w) ∈ F} =
      ⋃ m, {z | {w | (z, w) ∈ F ∧ w ∈ compactCovering W m}.Nonempty} := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨_, w, hw, _⟩ ↦ ⟨w, hw⟩⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_compactCovering W).symm ▸ mem_univ w)
    exact ⟨m, w, hw, hm⟩
  rw [h]
  exact MeasurableSet.iUnion fun m ↦
    (hF.isClosed_setOf_inter_nonempty (isCompact_compactCovering W m)).measurableSet

/-- **Measurable selection from a closed relation**: for a closed `F ⊆ Z × W`, with `W` a nonempty
σ-compact Polish space, there is a measurable `f : Z → W` with `(z, f z) ∈ F` for every `z` whose
section is nonempty. -/
lemma IsClosed.exists_measurable_forall_mem [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    [Nonempty W] (hF : IsClosed F) :
    ∃ f : Z → W, Measurable f ∧ ∀ z w, (z, w) ∈ F → (z, f z) ∈ F := by
  classical
  set D := {z | ∃ w, (z, w) ∈ F} with hD_def
  have hD : MeasurableSet D := hF.measurableSet_setOf_exists
  obtain ⟨f, hf, hfF⟩ := TauCeti.exists_measurable_forall_mem (Z := D)
    (M := fun z ↦ {w | ((z : Z), w) ∈ F}) (fun z ↦ hF.preimage (Continuous.prodMk_right (z : Z)))
    (fun z ↦ z.property)
    fun U hU ↦ measurable_subtypeVal (hF.measurableSet_setOf_inter_nonempty hU)
  refine ⟨fun z ↦ if hz : z ∈ D then f ⟨z, hz⟩ else Classical.arbitrary W,
    Measurable.dite hf measurable_const hD, fun z w hw ↦ ?_⟩
  have hz : z ∈ D := ⟨w, hw⟩
  simp only [hz, ↓reduceDIte]
  exact hfF ⟨z, hz⟩
