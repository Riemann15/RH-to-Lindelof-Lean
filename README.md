# From the Riemann Hypothesis to the Lindelöf Hypothesis

**Lean 4 formalization — release v7**  
Author of the project: Rafik Zeraoulia

## Result and scope

The target declaration is

```lean
theorem LindelofDisks.lindelof_of_riemann_hypothesis :
    RiemannHypothesis → CriticalLineLindelof
```

For each positive real epsilon, the conclusion asserts the existence of positive C and T ≥ 1 such that for every real t ≥ T, |ζ(1/2 + it)| ≤ C t^epsilon. The independent statement-level example in `TargetAudit.lean` checks that exact formulation. The classical implication is not claimed as a new mathematical theorem. This release does not prove RH, import an external RH proof, or establish an unconditional Lindelöf theorem.

## Verification provenance

On the user's Windows machine, the 12 core modules, 14 PNT+ modules, outer adapter and statement audit compiled. The user-reported terminal output gives only `propext`, `Classical.choice`, and `Quot.sound` for the final declaration. See `USER_REPORTED_AUDIT.txt`. This is reported local evidence, not a signed CI certificate or a fresh build of this reconstructed archive. See `RELEASE_STATUS.md` for the precise source provenance.

## Rebuild (Windows / Linux)

Install elan and Python 3, then from this directory run:

```text
lake update
lake exe cache get
lake env python verify_release.py
```

For an exact snapshot with `lake-manifest.json` already included, use `lake exe cache get` directly if the packages are present, or resolve the locked packages with Lake before fetching the cache. Do not change the direct pinned Mathlib revision. The verifier checks the manifest, records source hashes, fetches the 14 upstream files at the pinned commit, and compiles all 28 modules sequentially into a fresh temporary output directory. Internet access and sufficient storage for Mathlib are required. It rejects unexpected axiom dependencies and requires all target audit reports. A clean build produces `lean-check.log`, `axiom-audit.json`, and `pnt-observed-hashes.json`. The CI workflow performs the same check. The fresh verifier and CI workflow have not been run against Lean in the packaging environment.

## Exact archive from the already verified Windows project

Download this template ZIP and `export_verified_release.py` into Downloads. In the existing, successfully compiled v6 project, execute:

```cmd
python "%USERPROFILE%\Downloads\export_verified_release.py"
```

This creates `RH_to_Lindelof_Lean_v7_EXACT.zip` in Downloads. It copies the actual local Lean files and Lake manifest, records upstream and local source hashes, and includes relevant local audit-log lines when available. It does not copy compiled objects or recompile. Prefer this exact-source snapshot over the reconstructed template for archival publication. A subsequent clean build establishes that the exported source bytes compile independently. Old draft comments in the copied source may remain historical; the final statement and audit define the release scope.

## Dependencies and attribution

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, https://github.com/leanprover-community/mathlib4.
- PrimeNumberTheoremAnd (PNT+): `e9906138410f8f76ca66b9bc252d0993f3ee348c`, https://github.com/AlexKontorovich/PrimeNumberTheoremAnd. Its Abel-continuation and zeta norm estimates are reused via the original adapter `ZetaOuterPNT.lean`; that adapter credits Matteo Cipollina and the PNT+ contributors. Upstream source files are fetched from their original repository rather than redistributed here. The upstream licensing terms apply to those files.

The project author should choose the license for the original local source before public redistribution. No new license is assigned by this package.

## Source organization

`LindelofCore` and `DiskGeometry`: definitions and zero-free disk geometry. `LogBounds`, `LogBranch`, `ThreeCirclesProof`, `FirstInterpolation`, `Interpolation`: logarithm and two disk interpolations. `ZetaAssembly`: analytic assembly. `ZetaSeriesBounds`: center and inner estimates. `ZetaOuterPNT`: outer linear estimate and final implication. `AuditV3`, `CoreTargetAudit`, and `TargetAudit`: proof and statement audits. `AnalyticObligations`: interfaces used by the assembly.

For Zenodo metadata see `ZENODO_METADATA.md`. For GitHub, extract the exact-source ZIP into the repository root, retain `.github/workflows/lean-check.yml`, select a source license, and run the workflow before tagging a release.
