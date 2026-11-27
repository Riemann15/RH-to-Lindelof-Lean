# Suggested Zenodo deposit

**Title:** From the Riemann Hypothesis to the Lindelöf Hypothesis: A Lean 4 Formalization via Two-Disk Interpolation

**Resource type:** Software

**Version:** 7.0

**Creator:** Rafik Zeraoulia (confirm creator information and affiliation in the deposit form)

**Description:** This software formalizes the classical implication from the Riemann hypothesis to the positive-height Lindelöf hypothesis for the Riemann zeta function. The proof constructs a normalized holomorphic logarithm on a zero-free disk under RH, derives logarithmic bounds using Borel–Carathéodory and disk interpolation, and interpolates the zeta function on a larger disk to obtain subpower growth on the critical line. It combines center and inner Dirichlet-series estimates with a pinned PNT+ Abel-continuation estimate for the outer disk. In the reported local verification, the final declaration and a statement-level audit compiled, and its axiom dependencies were restricted to propext, Classical.choice and Quot.sound. The result is conditional on RH; it is neither a new proof of RH nor an unconditional proof of Lindelöf. The release contains pinned dependency information, source files and a clean-build verification workflow. Use the exact-source snapshot and record the fresh-build outcome in the deposit description.

**Keywords:** Lean 4; formal mathematics; Riemann hypothesis; Lindelöf hypothesis; Riemann zeta function; Hadamard interpolation; Borel–Carathéodory; analytic number theory; Mathlib.

**License:** Creator to choose for original source; preserve upstream license obligations.

**Related identifiers:** Add the GitHub repository and release URL once created. Use the Zenodo DOI assigned upon deposit in the eventual article. Do not invent a DOI or assert a successful CI run before it occurs.
