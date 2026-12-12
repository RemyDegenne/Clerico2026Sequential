# Blueprint outline

The contract between the blueprint chapters and the Lean files. Written 2026-12-12, on LMLExplore
`906e1d9`.

## Source and scope

- **[Cle26b]** E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2, in `source/`. One counter per environment type: Lemmas 1–6 in the main text
  (Lemma 5 is [Cle26c, Corollary 3]), Propositions 1–2, Theorem 1, Corollary 1; the appendix has
  Theorems 2–3, Lemmas 7–15, Corollary 2, Proposition 3.
- **[Cle26c]** E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
- **Scope** (the user's rule for paper projects): the numbered results of the main text and the
  four examples of §6, with the details of Appendix A that the axial example states. The appendix
  lemmas are proof steps: where the library proves a main-text result by another route, they are
  not formalized (the equality of suprema [Cle26b, Lemma 14, Corollary 2] and Carathéodory's
  refinement [Cle26b, Lemma 9] are not needed, see below).

## What the other project already proves

The paper project `RemyDegenne/Clerico2025Optimality` (coin betting, [Cle25]) derived its
Theorems 2–3 from this paper's Theorem 1, as LMLRoadmaps EValues Layer 4.4 asks, and proved it with
no `sorry`. Its library-shaped files are copied here from commit `9ae4f7b`, each crediting its
source in its module docstring, with the module prefix changed. Novikov's separation theorem has
since merged into LMLExplore (PR #911), so that file is not copied: `HyperplaneSelection.lean` uses
LMLExplore's `MeasureTheory.exists_measurable_ge_of_analyticSet`. The other files are in open pull
requests to LMLExplore (#901, #906, #910, #912), or still to be ported.

| File in `ForLMLExplore/` | Contents | Results of [Cle26b] |
|---|---|---|
| `Analysis/Convex/MeanHull.lean`, `Analysis/Convex/Face.lean` | means fill the convex hull; faces | Lemmas 7, 8 |
| `MeasureTheory/Constructions/Polish/SemiAnalytic.lean` | semi-analytic functions, analytic sandwich | |
| `MeasureTheory/Constructions/Polish/HyperplaneSelection.lean` | Borel selection of hyperplanes | Lemma 5 = [Cle26c, Corollary 3] |
| `EValues/MeanNull/Basic.lean` | `meanNull`, `effectiveDomain`, `meanSupport`, `meanBets`, `affineEVar` | Lemmas 1, 2, 10 |
| `EValues/MeanNull/CompleteClass.lean` | one-step complete class | Proposition 1, one-step half of Lemma 4 |
| `EValues/MeanNull/Sequential.lean` | `condMeanNull`, `affineWealth` | Lemma 3 |
| `EValues/EProcess/TreeLaw.lean`, `Envelope.lean`, `SemiAnalyticEnvelope.lean`, `EValues/MeanNull/SemiAnalytic.lean` | finitely supported continuations, the finitary envelope, its upper semi-analyticity | Proposition 3, in the finitary form |
| `EValues/MeanNull/SequentialCompleteClass.lean` | the sequential complete class; maximality of products for an equality constraint | Theorem 1 (with a nonempty null), the maximality part of Corollary 1 |

New here: `EValues/MeanNull/Maximal.lean` defines `maximalBets` (`Λ^max`).

## Modelling

As in the copied library: `𝓧` a measurable space (standard Borel where the paper's argument needs
it), `V` a finite-dimensional real inner product space with its Borel σ-algebra, `Φ : 𝓧 → V`
measurable, `S` convex; sequences `ℕ → 𝓧` with `Filtration.piLT`; e-processes are LMLExplore's
`IsEProcess`, to which the headline Theorem 1 adds the paper's `E 0 ≤ 1`; maximal and minimal
complete classes are LMLExplore's `Filter.IsAdmissible ⊤` and `Filter.IsMinimalCompleteClass ⊤`.
Matrices of the examples are vectors of `EuclideanSpace ℝ (Fin d × Fin d)`, whose inner product is
the trace inner product.

## Part I (namespace `Clerico2026Sequential`, one file per result in `Cle2026b/`)

### Chapter `onestep.tex` (area A)

| Label | Result | Lean | Route |
|---|---|---|---|
| `lem:XP` | Lemma 1 | `lemma_1` | `measurableSet_effectiveDomain`, `ae_mem_effectiveDomain` |
| `lem:EePevar` | Lemma 2 | `lemma_2` | `isEVar_affineEVar` |
| `prop:evar` | Proposition 1 | `proposition_1` | `isEVar_meanNull_iff` |

### Chapter `sequential.tex` (area A)

| Label | Result | Lean | Route |
|---|---|---|---|
| `lem:EePinfeproc` | Lemma 3 | `lemma_3` | `isEProcess_affineWealth` |
| `thm:eprocess-maj` | Theorem 1, with `E 0 ≤ 1` | `theorem_1` | `isEProcess_condMeanNull_iff` when the null is nonempty; an empty null makes both sides say `E 0 ≤ 1` |
| `lem:dom` | Lemma 4, for every member of the conditional null | `lemma_4` | the paper's proof: grafting a finitely supported first step onto arbitrary continuation laws (the library's version is over finitely supported continuations) |
| `lem:gem` | Lemma 5 | `lemma_5` | `exists_measurable_le_inner_real` |

### Chapter `minimal.tex` (area B, needs area D)

| Label | Result | Lean | Route |
|---|---|---|---|
| `lem:mcc` | Lemma 6 | `lemma_6` | the paper's proof: `D_λ` compact (`lem:bets-bounded`), `F` upper semicontinuous; the Borel maximum and maximizer come from Borel sets with compact sections (area D) |
| `prop:mcc` | Proposition 2 | `proposition_2` | Proposition 1, Theorem 1, Lemma 6; `exists_isMinimalCompleteClass_iff` |
| `cor:mcc` | Corollary 1 | `corollary_1` | exactness of the affine e-variables (`isExactEVar_affineEVar_singleton`), `isAdmissible_affineWealth_singleton`, Theorem 1 |

### Chapter `examples.tex` (area C)

| Label | Result | Lean |
|---|---|---|
| `ex:ball` | bounded multivariate mean | `example_bounded_mean` |
| `ex:median` | median | `example_median` |
| `ex:covariance` | zero mean under a covariance bound | `example_covariance` |
| `ex:axial` | axial concentration, Appendix A | `example_axial` |

## Part II

### Chapter `library.tex` (area D)

- `lem:compact-sections`: a Borel subset of `X × Y`, `X`, `Y` Polish, with compact sections has a
  Borel projection and a Borel uniformization (Arsenin–Kunugui for compact sections, Kechris
  Theorem 28.8, from Novikov's separation theorem, now LMLExplore's
  `AnalyticSet.exists_measurableSet_superset_iInter_eq_empty`). Not in Mathlib, Tau Ceti or
  LMLExplore. File `ForLMLExplore/MeasureTheory/Constructions/Polish/CompactSections.lean`.
- `lem:bets-bounded`: bets in the direction of `aff Φ(D)` lie in a ball of radius `1/r`
  [Cle26b, proof of Lemma 6].

## Dependencies

A uses only the copied library; C is independent; D is independent; B needs D. Three areas (A, C,
D) can run at once, then B.
