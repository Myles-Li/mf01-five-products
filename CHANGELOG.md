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
