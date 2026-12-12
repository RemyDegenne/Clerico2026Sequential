# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Clerico2026Sequential/`.

**Status.** Phase 1 (2026-12-12): every challenge is generated and compiles; none is proved yet,
and `scripts/comparator-verify.sh` has not been run.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Clerico2026Sequential.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Lemma1 | `lemma_1` |
| Lemma2 | `lemma_2` |
| Proposition1 | `proposition_1` |
| Lemma3 | `lemma_3` |
| Theorem1 | `theorem_1` |
| Lemma4 | `lemma_4` |
| Lemma5 | `lemma_5` |
| Lemma6 | `lemma_6` |
| Proposition2 | `proposition_2` |
| Corollary1 | `corollary_1` |
| ExampleBoundedMean | `example_bounded_mean` |
| ExampleMedian | `example_median` |
| ExampleCovariance | `example_covariance` |
| ExampleAxial | `example_axial` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
