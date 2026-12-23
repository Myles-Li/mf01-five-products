# Release 1.3 · 23 December 2026

The [preprint](paper/main.pdf) now uses the JMLR preprint layout. It retains the 12 sections, both appendices, all eight numbered equations, both tables and the three cited works. Section 12 records the scope of the [v1.2 Lean supplement](lean/branch176/README.md). The links now target v1.3, including the repaired v1.1 data. The [earlier edition](https://github.com/Myles-Li/mf01-five-products/releases/tag/v1.2) remains available.

The [build instructions](paper/BUILD.md) include a pinned download and digest for the unmodified external style. The release checks cover a clean PDF build, page inspection, comparison of the mathematical source with v1.2 and the standard, algebra and appendix checks in [REPRODUCE.md](REPRODUCE.md). The certificate files and Lean sources are unchanged. This edition does not repeat the full native row checks or recompile Lean.

The construction attains 156. The unconditional Lean bound is 224. The computer-assisted upper claim of 165 still needs review. No new theorem or journal publication is claimed.

# Release 1.2 · 22 December 2026

The [branch proof](lean/branch176/README.md) formalizes the seven exceptional parameters for $(11,16)$ and the zero scaling slice in the separated, unequal-value case. It connects these exclusions to `MF01.strict_probe`. New certificates handle the point at $T=7$ without assuming that its coordinate lies outside the prime field. The terminal proof for ordinary parameters is conditional on six recovery equations. The two concrete matrix obligations and the equal-value cases remain open.

All 34 new modules were compiled in isolation against a prebuilt Lean 4.33.1 base whose source manifests matched v1.1. Lean's own `leanchecker` replayed the modules against their imports. The 42 declarations in [Audit176](lean/branch176/Audit176.lean) use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No full rebuild of the base or third-party review is claimed.

Reconstruction matched 20 generated Lean sources and 524 witness files byte for byte. The native check separately replayed the 36 initial relations and six targets in both charts, then checked all 2342 columns through coefficient 31188. [Reproduction instructions](REPRODUCE.md#seven-parameters-in-the-176-branch) distinguish these tests and the new input checks.

The paper, original proof sources and original mathematical certificates are unchanged. The construction gives 156, the unconditional Lean upper bound remains 224 and the computer-assisted upper claim of 165 still awaits review. The [v1.1 release](https://github.com/Myles-Li/mf01-five-products/releases/tag/v1.1) remains available.

---

# Release 1.1 · 18 December 2026

A reader can now reproduce the two sum-27 appendix checks from a fresh download. The original [v1.0 archive](https://github.com/Myles-Li/mf01-five-products/releases/tag/v1.0) passed its file manifest but omitted the entire `cert_hankel27` directory. The Hankel checker also read temporary basis, coefficient and pivot files even when called without a rebuild flag. This revision fixes both problems.

- Restored the nine NumPy files (3,274,213 bytes) and the twelve numerical [reference files](supplement/cert_hankel27/reference/). The original [data provenance and format](supplement/cert_hankel27/README.md) and [reproduction guide](REPRODUCE.md#hankel-and-rhs-appendices) distinguish reading certificates, computing ranks and starting from the equations.
- Added `verify.py --appendix`, isolated the native generators and kept the original numerical comparisons. The default checker also validates an explicit required inventory. The [archive tool](scripts/release.py) checks all members against the manifest. [Regression tests](scripts/test_appendix.py) exercise missing, shortened and corrupted inputs, including an altered solution whose checksum has been recomputed.
- Retained the invitation to help with Lean on the default branch. The paper, Lean sources, original license and main sum-27 elimination data are byte-identical to v1.0. The auxiliary prime-field checks do not establish the full upper bound.

## Checks for this revision

The release test uses a clean extraction, Python 3.13.7, NumPy 2.3.2 and python-flint 0.9.0 on Windows x64. Native calculations use MSVC, AVX2 and a single CPU core. A preliminary clean run took about 12 seconds for the default Hankel checks and 33 seconds for all 39 RHS systems. These are indicative wall times on one machine, excluding installation and the full repository hash scan.

The release tests include the standard and algebra verifiers, both appendix commands, six independent rank checks, three finite minor checks and the negative tests. The isolated native replay used the four distributed C++ sources and took about 19 minutes (1,149 seconds) for all three cases. The combined `--rebuild --ranks --rhs` run checks three regenerated tables, 42 ranks, three selected finite determinants and 39 rebuilt solutions, including a separate seven-column reconstruction. The saved-table `--ranks` path is also exercised separately for case 1.

This revision does not rerun the large all-column polynomial identities in `replay27.py full` or `scripts/replay168.py --rows`, the unrelated exploratory programs, the Lean builds or the paper typesetting. Those checks and the mathematical case arguments are separate from this repair. See the original record below for the earlier scope. No new theorem, complete formalization or external review is claimed.

---

# Release 1.0 · 16 December 2026

The first public release includes a 14-page English preprint, original Chinese mathematical derivations, exact certificates and the existing Lean proof sources. The research question is the five-product endpoint subproblem of MF-01.

## Repeated for this release

- Rechecked the lower bound with rational arithmetic and with a separate interval computation.
- Replayed all 22 sextic multiplier identities and the determinant-10 obstruction. Repeated selected late-coefficient and ramified triple-root checks.
- Ran `replay27.py ends` for scores 180, 176 and 170. This covers inputs, fixed slices and terminal substitutions.
- Rebuilt the distinct-value matrix for $(12,14)$ from the 17 equations. Its 221,163,452 bytes matched the recorded SHA-256. The first Windows run stopped when launching the next executable by relative path. After correcting that path, resumed using a byte-identical matrix verified by hash. Recomputed all 13 fixed fibres, reconstructed the small matrices at 4 and 10, and checked the terminal calculation by two implementations.
- Compared all files in the three [Lean input lists](lean/verification/) with their archived hashes, checked the local import closure and scanned the released Lean sources for proof placeholders. No new Lean build was run.

## Recorded earlier

The complete polynomial row checks were performed during the original investigation. See the [sum-27 run](supplement/audit_full27_dec15.log) and the [seven-row scalar check](supplement/scalar168/repair.log). These expensive steps were not repeated during packaging. The published [reproduction guide](REPRODUCE.md) explains how to repeat them.

The earlier Lean runs prove 224 and reduce the proposed improvement to four remaining systems. The proof of 165 depends on the linked mathematical case analyses. Neither the full upper-bound argument nor the lower certificate is claimed as an end-to-end Lean theorem.

## Editorial scope

The supplement retains original mathematical notation, intermediate status paragraphs and the corrections identified in the [reading guide](PROOF_GUIDE.md). It omits private working records, dependency downloads, executables, machine-specific command paths and untested Lean work. Paths in historical proof notes have been adjusted where necessary to point at distributed material or regeneration instructions. All computations described as independent are internal cross-checks.
