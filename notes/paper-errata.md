# Errata of *Sequential testing of conditionally constrained hypotheses*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Appendix A: "unicorn distribution"

- **Where:** arXiv:2606.06769v2, Appendix A, case `ρ < 1/2`, definition of `P_⋆`.
- **Error:** `Q` is called "the unicorn distribution on `S²`".
- **Correction:** the uniform distribution on `S²`, as in the case `ρ ≥ 1/2`.
- **Lean:** `Clerico2026Sequential.example_axial`.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-12.
