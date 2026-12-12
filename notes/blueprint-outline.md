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
LMLExplore's `MeasureTheory.exists_measurable_ge_of_analyticSet`. The other files are
in that project's pull requests to LMLExplore, or still to be ported: `PAPER_ROADMAP.md` gives the
state of each.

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
| `lem:dom` | Lemma 4, for every member of the conditional null | `lemma_4` | the paper's proof: grafting a finitely supported first step onto arbitrary continuation laws, `lem:prepend`, `lem:graft-time`, `lem:graft` (the library's version is over finitely supported continuations); the proof does not use the paper's two assumptions on the null |
| `lem:gem` | Lemma 5 | `lemma_5` | `exists_measurable_le_inner_real` |

### Chapter `minimal.tex` (area B, with the new lemmas of `library.tex`)

| Label | Result | Lean | Route |
|---|---|---|---|
| `lem:mcc` | Lemma 6 | `lemma_6` | `exists_measurable_mem_maximalBets`: the paper's proof, with `z⋆` from `lem:relint-point` and compactness from `lem:bets-bounded`; the Borel maximum and maximizer come from `lem:closed-selection`, in place of the Arsenin–Kunugui theorem |
| `prop:mcc` | Proposition 2 | `proposition_2` | `isMinimalCompleteClass_affineEVar_maximalBets`, `isMinimalCompleteClass_predictableWealths`; maximality of the products is `lem:maximal-products` |
| `cor:mcc` | Corollary 1 | `corollary_1` | exactness of the affine e-variables (`isExactEVar_affineEVar_singleton`) with `lem:exact-maximal`, then Proposition 2 |

### Chapter `examples.tex` (area C)

| Label | Result | Lean | Route |
|---|---|---|---|
| `ex:ball` | bounded multivariate mean | `example_bounded_mean` | support function attained at `ε λ / ‖λ‖` |
| `ex:median` | median | `example_median` | at `(1/2, 1/4)` when `b = 0`, at `(1/4, 1/2)` when `a = 0` |
| `ex:covariance` | zero mean under a covariance bound | `example_covariance` | at `(0, I)` |
| `ex:axial` | axial concentration, Appendix A | `example_axial` | at `∑ w_k b_k b_kᵀ`, with `b` the eigenvectors |

The maximal bets of all four come from `lem:attained-support` and `lem:attained-maximal`
(`ForLMLExplore/EValues/MeanNull/AttainedSupport.lean`, R22 of `PAPER_ROADMAP.md`): a bet is maximal
when its support function is attained at a mean whose laws charge the effective domain. For the axial
example this replaces the uniform law on the sphere in Appendix A by finitely supported laws, one for
each point to charge. The linear algebra of `x xᵀ` that the last two examples share
(`def:outer-sq`, `lem:outer-sq-psd`, `lem:outer-sq-spectral`) is in `Cle2026b/OuterSquare.lean`.

## Part II

### Chapter `library.tex` (area B)

- `lem:closed-selection`: for `Z` a topological space with measurable open sets and `W` a σ-compact
  Polish space, a closed `F ⊆ Z × W` has a Borel projection on `Z` and a Borel selection over it, from
  Tau Ceti's Kuratowski–Ryll-Nardzewski theorem `TauCeti.exists_measurable_forall_mem`. File
  `ForLMLExplore/MeasureTheory/Constructions/Polish/ClosedSelection.lean`. LMLExplore's open #916
  ports it (R16 of `PAPER_ROADMAP.md`), with the selection of maximizers that the proof of `lem:mcc`
  uses as a general theorem.
- `lem:relint-point`: a point `z⋆ ∈ S` in the relative interior of `C = conv Φ(D)`, described by its
  directions: from `z⋆` one can move inside `C` in every direction of `aff C`.
- `lem:bets-bounded`: the bets in the direction of `aff Φ(D)` form a bounded set
  [Cle26b, proof of Lemma 6], by the uniform boundedness principle, with no explicit radius.
- `lem:maximal-affine`, `lem:exact-maximal`: maximality among the affine e-variables suffices, and a
  bet is maximal when each point of the effective domain is charged by a member of the null under
  which its affine e-variable has mean `1`. The second one serves the examples too.

Changed on 2026-12-12, at the tagging of `PAPER_ROADMAP.md`: the first outline planned the theorem
on Borel sets with compact sections [Kec95, Theorem 28.8] here, as the paper uses the
Arsenin–Kunugui theorem [Kec95, Theorem 18.18] in its proof of Lemma 6. The dominating bets are cut
out by linear inequalities that depend on `λ` continuously, but for the number `σ(λ)`, which is Borel
in `λ`. So they define a closed relation between `(σ(λ), λ, a)` and the dominating bet, and closed
relations suffice (proof of `lem:mcc` in the blueprint). No countable dense family is needed.

The general forms of Lemma 6 and Proposition 2 go to `ForLMLExplore/EValues/MeanNull/Maximal.lean`
and `MinimalCompleteClass.lean` (R23 and R17 of `PAPER_ROADMAP.md`), and the files of `Cle2026b/`
specialize them: LMLRoadmaps EValues 4.4 asks for them.

## Dependencies

A uses only the copied library; C is independent; B uses the copied library and its own lemmas of
`library.tex`. The three areas (A, B, C) can run at once.
