# Paper roadmap: Sequential testing of conditionally constrained hypotheses

Paper: RemyDegenne/Clerico2026Sequential · LMLExplore 906e1d934ae0 · LMLRoadmaps 46bbb375594b · Refreshed 2026-12-12

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Admissible elements, complete classes and minimal complete classes in an order | exists | `Filter.IsMinimalCompleteClass` | – | |
| R2 | E-processes | exists | `ProbabilityTheory.IsEProcess` | – | |
| R3 | The filtration of the past observations on sequences | exists | `MeasureTheory.Filtration.piLT` | – | |
| R4 | Sequential nulls, and products of conditional e-variables as test supermartingales | exists | `ProbabilityTheory.isTestSupermartingale_prod_sequentialNull` | – | |
| R5 | Novikov's separation theorem and Borel majorants of functions with analytic superlevel sets | exists | `MeasureTheory.AnalyticSet.exists_measurableSet_superset_iInter_eq_empty` | – | |
| R6 | The Kuratowski–Ryll-Nardzewski measurable selection theorem | exists | `TauCeti.exists_measurable_forall_mem` | – | |
| R7 | The means of a vector statistic fill the convex hull of its range, and faces of that hull | exists | `MeasureTheory.mem_convexHull_range_iff` | merged #906 | `ForLMLExplore/Analysis/Convex/MeanHull.lean`, `ForLMLExplore/Analysis/Convex/Face.lean` |
| R8 | Upper and lower semi-analytic functions, their API, and the analytic sandwich | target | EValues 4.4 | PR #901 | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` |
| R9 | Borel selection of dominating hyperplanes | target | EValues 4.4 | PR #913 | `ForLMLExplore/MeasureTheory/Constructions/Polish/HyperplaneSelection.lean` |
| R10 | The null of a mean in a convex set: effective domain, support function, bets, affine e-variables | target | EValues 1.4 | PR #912 | `ForLMLExplore/EValues/MeanNull/Basic.lean` |
| R11 | The one-step complete class for a mean in a convex set | target | EValues 1.4 | proved | `ForLMLExplore/EValues/MeanNull/CompleteClass.lean` |
| R12 | The conditional null of a mean, predictable affine wealths, and their test supermartingale property | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/Sequential.lean` |
| R13 | The continuation envelope of a process and the grafting of finitely supported continuations | target | EValues 4.4 | PR #910 | `ForLMLExplore/EValues/EProcess/TreeLaw.lean`, `ForLMLExplore/EValues/EProcess/Envelope.lean` |
| R14 | The envelope by backward induction and its upper semi-analyticity | target | EValues 4.4 | proved | `ForLMLExplore/EValues/EProcess/SemiAnalyticEnvelope.lean`, `ForLMLExplore/EValues/MeanNull/SemiAnalytic.lean` |
| R15 | The sequential complete class for a conditional mean in a convex set, and maximality for an equality constraint | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/SequentialCompleteClass.lean` |
| R16 | Measurable selection from a closed relation, and of maximizers under closed constraints | target | EValues 4.4 | PR #916 | `ForLMLExplore/MeasureTheory/Constructions/Polish/ClosedSelection.lean` |
| R17 | The minimal complete classes of e-variables and e-processes for a mean in a convex set | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/MinimalCompleteClass.lean` |
| R18 | The one-step null, its complete class, the sequential complete class and the selection of linear functionals, as the paper states them | paper | | proved | `Cle2026b/Lemma1.lean`, `Cle2026b/Lemma2.lean`, `Cle2026b/Proposition1.lean`, `Cle2026b/Lemma3.lean`, `Cle2026b/Theorem1.lean`, `Cle2026b/Lemma5.lean` |
| R19 | One-step domination over every member of the conditional null | paper | | proved | `Cle2026b/Lemma4.lean` |
| R20 | Maximal bets and minimal complete classes, as the paper states them | paper | | proved | `Cle2026b/Lemma6.lean`, `Cle2026b/Proposition2.lean`, `Cle2026b/Corollary1.lean` |
| R21 | The four examples: bounded multivariate mean, median, zero mean under a covariance bound, axial concentration | paper | | proved | `Cle2026b/ExampleBoundedMean.lean`, `Cle2026b/ExampleMedian.lean`, `Cle2026b/OuterSquare.lean`, `Cle2026b/ExampleCovariance.lean`, `Cle2026b/ExampleAxial.lean` |
| R22 | A criterion for maximal bets: the support function attained at a mean whose laws charge the effective domain | staged | S1 | proved | `ForLMLExplore/EValues/MeanNull/AttainedSupport.lean` |
| R23 | Maximal bets: they form a Borel set, and a Borel map sends each bet to a maximal bet that dominates it | target | EValues 4.4 | proved | `ForLMLExplore/EValues/MeanNull/Maximal.lean` |

## Notes

- **Items shared with another paper.** The files of R7–R15 are copied from the paper project
  `RemyDegenne/Clerico2025Optimality` at `9ae4f7b` (see `notes/blueprint-outline.md`), whose own
  `PAPER_ROADMAP.md` lists them too, with notes on each port. Its numbers are, in order: R7 is R11
  there, R8 is R8, R9 is R10, R10 is R12, R11 is R13, R12 is R14, R13 is R15, R14 is R16, R15 is
  R17.
  - The pull requests #901, #906, #910, #912 and #913 are that paper's: their bodies have
    `Paper: RemyDegenne/Clerico2025Optimality` and its item numbers. A refresh here must look them
    up by number, or with that paper's name, since the search by this paper's name does not find
    them.
  - **Before porting R11, R12, R14 or R15**, list the pull requests of both papers. If one of them,
    open or merged, has the item, open no second one: set the status here to its number instead. On
    2026-12-12 none did.
  - None of the four can be ported before the pull requests it rests on are merged: R11 needs #912;
    R12 needs #912; R14 needs #901, #910 and #912; R15 needs all of them, #913, and R11, R12 and
    R14.
- R1: the paper's *maximal* e-variables and e-processes are `Filter.IsAdmissible ⊤`, and its
  *majorising* classes are `Filter.IsCompleteClass ⊤`. A complete class of admissible elements is
  minimal by `Filter.IsCompleteClass.isMinimalCompleteClass`.
- R5: at the pin since #911. `HyperplaneSelection.lean` uses the majorant
  `MeasureTheory.exists_measurable_ge_of_analyticSet`.
- R7: merged after the pin, so the copies stay until the final bump. #906 changes the statements:
  `Convex.ae_mem_of_integral_mem_of_isExtreme` needs no measurability of the face,
  `Convex.isLeast_setOf_sub_mem_faceDirection` and `Convex.exists_forall_sub_mem_faceDirection` give
  the smallest face, and `Convex.exists_forall_snd_le_add_map_sub`, at a point of the intrinsic
  interior, replaces `Convex.exists_forall_le_one_add_map_sub`.
- R8: #901 names the definitions `MeasureTheory.UpperSemianalytic` and `LowerSemianalytic`. The
  headline `lemma_5` is stated with the local `UpperSemiAnalytic`, so the final bump renames it
  there and in its comparator challenge. #901 does not have `ennreal_add`, `ennreal_finsetSum`,
  `ennreal_mul_left`, `coe_ereal`, `sub_const_ereal` and `ite_bot`: the ports of R14 and R15 bring
  those that they use, unless #901 gains them first.
- R9: #913 assumes that the sets `{p | c < f p}` are analytic, with no name for such functions, and
  proves the selection without the sandwich of R8. [Cle26b, Lemma 5] is its
  `MeasureTheory.exists_measurable_le_inner_of_analyticSet`, for real `f` through the coercion to
  `EReal`.
- R10: #912 defines the effective domain for any set of measures, as
  `ProbabilityTheory.effectiveDomain (meanNull Φ S)`, names the affine span of the values of `Φ` on
  it `ProbabilityTheory.meanSpan Φ S`, needs no measurable singletons, and does not expose the
  definitions. The ports of R11, R12, R14, R15, R17, R22 and R23 start from these forms. It does not
  have the finitely supported members of the null, nor the identification of `meanNull` with
  `ProbabilityTheory.meanEqNull` for an equality constraint on `[0, 1]`: the port of R11 brings both.
- R11: EValues 1.4 asks for the domination on the effective domain, for any convex `S`
  [Cle26b, Proposition 1]. `ProbabilityTheory.exists_mem_meanBets_le_affineEVar` is the one-step half
  of [Cle26b, Lemma 4], over the finitely supported members.
- R12: the Conventions of EValues ("Nulls") ask for validity on the largest null, so the port states
  the test supermartingale property for
  `sequentialNull (fun _ _ ↦ meanNull Φ S) (fun k ω ↦ ω k) Filtration.piLT`, and keeps
  `condMeanNull Φ S`, the integrable form of [Cle26b, §2], with the inclusion
  `ProbabilityTheory.condMeanNull_eq_sequentialNull_inter`.
- R13: #910 has no strategies: the envelope is the recursion `finitaryEnvelopeWithin`, the laws are
  the inductive predicate `IsTreeLaw`, and the mixtures of continuations are
  `finsetSum_smul_mem_sequentialNull`.
- R14: with #910, `finitarySnell` is `finitaryEnvelopeWithin`, so the port adds no second recursion.
  What remains is the one-step supremum over the weights and locations of finitely many atoms, its
  upper semi-analyticity by induction, and the case of `meanNull`.
- R15: EValues 4.4 also asks, in the same bullet group, for the inequality constraints `Φ = g`,
  `S = (-∞, 0]^ι` and [WSR24, Proposition 2], both derived from the theorem. The minimal complete
  classes are R17 and R23: `Clerico2025Optimality` leaves that part of the target open.
- R16: until 2026-12-12 this item also had the maximal bets, which are now R23: #916, whose `Item:`
  line is R16, ports only the selection. It has the content of `ClosedSelection.lean`
  (`IsClosed.measurableSet_setOf_exists_mem`, along a σ-compact set, and
  `IsClosed.exists_measurable_forall_mem`, whose conclusion reads
  `∀ z, (∃ w, (z, w) ∈ F) → (z, g z) ∈ F`), and a theorem that the paper repository does not state,
  extracted from the proof of R23: `IsClosed.exists_measurable_forall_mem_isMaxOn`, a measurable
  choice of the maximizers of an upper semicontinuous function under closed constraints, with a
  measurable maximal value. This theorem replaces both uses of the Arsenin–Kunugui theorem
  [Kec95, Theorem 18.18], which no dependency has, in the proof of [Cle26b, Lemma 6]. #916 does not
  depend on #913, whose `MeasureTheory.AnalyticSet.exists_measurable_forall_mem` selects under closed
  constraints indexed by the sections of an analytic set, with no maximizers.
- R17: it rests on R11, R12, R15 and R23. Both classes are stated with
  `Filter.IsMinimalCompleteClass ⊤`, everywhere and not almost surely. The e-processes are for
  `condMeanNull Φ S` (`ProbabilityTheory.isMinimalCompleteClass_predictableWealths`) and for the
  sequential null of R12
  (`ProbabilityTheory.isMinimalCompleteClass_predictableWealths_sequentialNull`), which contains the
  first null and so has fewer e-processes: the second is derived from the first.
  [Cle26b, Corollary 1] is the case `S = {m}`, where every bet is maximal
  (`ProbabilityTheory.maximalBets_singleton`). It implies
  `ProbabilityTheory.isAdmissible_affineWealth_singleton` of R15.
- R18: specializations of R9–R12 and R15. `theorem_1` has the extra hypothesis `E 0 ≤ 1` on its left
  side and no assumption that the null is nonempty, which the library theorem needs.
- R19: the library needs the domination only over finitely supported continuations (R11, R13). The
  paper's form, for every `Q` in the conditional null, grafts a finitely supported first step onto
  the laws `Q`. `ProbabilityTheory.sum_smul_mem_continuationNull` (R13) already does the mixture. No
  target asks for this form.
- R21: the matrices of the examples are vectors of `EuclideanSpace ℝ (Fin d × Fin d)`, whose inner
  product is the trace inner product. The examples name no object that another paper would reuse.
  Their maximal bets all come from the criterion of R22.
- R22: `ProbabilityTheory.mem_maximalBets_of_meanSupport_eq_inner`, from
  `ProbabilityTheory.mem_maximalBets_of_forall_exists_lintegral_eq_one` of R23, and the support
  function at an attained maximum, `ProbabilityTheory.meanSupport_eq_inner`. The hypothesis on the
  laws of mean `y` is `effectiveDomain Φ S ⊆ effectiveDomain Φ {y}`. The file also has the
  monotonicity of the effective domain, which #912 has for any set of measures
  (`ProbabilityTheory.effectiveDomain_mono`), and the real form of the bets and of their affine
  e-variables at a finite support function, API of R10 that the port can put in its file. It rests on
  R10 and R23.
- R23: EValues 4.4, "Restricting the bets to those whose affine e-variables are maximal gives the
  minimal complete class", needs [Cle26b, Lemma 6] with Borel maps, since the bets of an e-process
  are Borel functions of the past. `ProbabilityTheory.exists_measurable_mem_maximalBets` is this
  lemma, on any measurable space with measurable singletons and for any convex `S` with a nonempty
  null.

  It rests on R10 (#912), R16 (#916) and R11, through `ProbabilityTheory.isEVar_meanNull_iff`: a bet
  maximal among the affine e-variables is maximal among all of them. Of the file of R15 it uses only
  `ProbabilityTheory.isExactEVar_affineEVar_singleton`, which rests on R10 alone and can come with
  this port. So the port waits for #912, #916 and the port of R11, not for R15.

  With #916, one application of `IsClosed.exists_measurable_forall_mem_isMaxOn` replaces the two
  steps of the local proof (the maximal value, then the bet that has it). Take for `Ω` the subtype of
  the bets `λ`, for `z λ` the pair `(σ(λ), λ)`, a Borel function of `λ`, for `F` the relation "`η` is
  a bet above `λ`", linear inequalities in `η` and so a closed relation, and for the objective the
  value of the affine e-variable of `η` at `y₀`, `1 + ⨅ s, ⟪η, y₀ - s⟫` in `EReal` over the `s ∈ S` in
  the affine span, upper semicontinuous as an infimum of continuous functions.
  `exists_max_domRel` gives the maximizers. The maximal bets are then the bets `λ` whose own value at
  `y₀` is the maximal one, a Borel set.

  With #912 the affine span of the values of `Φ` is `ProbabilityTheory.meanSpan Φ S`, and
  `ProbabilityTheory.convex_meanBets` is there. With #906, a point of `S` in the intrinsic interior
  can replace `ProbabilityTheory.exists_mem_forall_direction_add_smul_mem`. `isClosed_meanBets`,
  `coe_toReal_meanSupport` and `affineEVar_eq_ofReal` are API of R10 that the port can put in its
  file.

## Proposed targets

### S1. A criterion for maximal bets against a mean in a convex set

Let `Φ : 𝓧 → V` be a measurable statistic with values in a finite-dimensional real inner product
space and `S ⊆ V` convex. A bet `λ` whose support function `σ(λ)` is attained, over the feasible means,
at a point `y ∈ S` in the relative interior of the convex hull of the values of `Φ` on the effective
domain is maximal: its affine e-variable has mean `1` under laws of mean `y`, which charge every point
of the effective domain. For an equality constraint `S = {m}` every bet satisfies the condition
[Cle26b, Corollary 1]. With it, the minimal complete classes of the standard inequality constraints:
a mean in a ball of radius `ε < 1` in the unit ball of a finite-dimensional space, where every bet is
maximal; a quantile of level in `(0, 1)`, where the maximal bets are one-sided; a zero mean under a
covariance
bound, where every bet is maximal [Cle26b, §6].
