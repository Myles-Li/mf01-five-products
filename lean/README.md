# Lean 4 archive

## New proof modules in v1.2

[The $(11,16)$ supplement](branch176/README.md) contains **34 additional Lean files** with separate [build and replay instructions](branch176/README.md#reproduction). Once the base targets below are built, run its `check.sh` from `lean/branch176` in the Lake environment. The base Lake targets alone do not check the extension.

[`strict176`](branch176/Joined.lean) eliminates seven exceptional parameters when residue endpoints and values remain distinct. [`strictMatrix`](branch176/Matrix176.lean) requires two additional matrix hypotheses. The unconditional bound remains 224.

## Original base

The frozen v1.1 base has **1,162 Lean files**, including three audit entry points and five additional modules for a separate approach. It contains no downloaded toolchain, dependency cache or compiled objects. The package name `mf01_upper168` is historical.

## Inspect the statements first

| File | What the proof establishes |
| --- | --- |
| [Definitions](NLA/MF01/Definitions.lean) | At most five shared product instructions with arbitrary free linear combinations. |
| [Bridge](NLA/MF01/Bridge.lean) | The real row and endpoint conditions called `Candidate`. |
| [Bound224](NLA/MF01/Bound224.lean) | `MF01.bound224` gives $ab\le224$ unconditionally. |
| [StrictSix](NLA/MF01/StrictSix.lean) | `MF01.exclude31_7` removes $(7,24)$. The strict threshold includes equality at 168. |
| [StrictFour](NLA/MF01/StrictFour.lean) | Complete exclusions of $(8,21)$ and $(9,19)$ in either order. `MF01.contact_box` and `MF01.strict_four` apply to all admissible programs. |
| [StrictProbe](NLA/MF01/StrictProbe.lean) | Every violation of 165 implies `LiftFiltered 10 17`, `LiftFiltered 11 16`, `ProbeFiltered` or `ContactBalanced`. All four exclusions remain to be proved. |

The contact hypotheses use divisibility. They allow higher multiplicities. The target for a future final theorem is the statement in [Bound224](NLA/MF01/Bound224.lean) with conclusion `a * b ≤ 165`.

## Reproduce the archived checks

Use Lean 4.33.1 via [lean-toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). The dependency lockfile is included. In this directory, with Git and Elan available, run the following in a POSIX shell. Dependency downloads and the first build may be substantial.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake build NLA.MF01.Bound224 NLA.MF01.Reduction13
lake env lean Audit30.lean
lake build NLA.MF01.StrictFour
lake env lean AuditFour.lean
lake build NLA.MF01.StrictProbe
lake env lean AuditProbe.lean
```

The audit files contain the original `#print axioms` commands. For each reported theorem, check that the only axioms used are among `propext`, `Classical.choice` and `Quot.sound`. Investigate any additional axiom or placeholder. These commands invoke Lean. In contrast, `python -B verify.py --integrity-only` from the repository root compares bytes only.

## Provenance

| Checkpoint | SHA-256 list | Earlier build and axiom output |
| --- | --- | --- |
| 224 | [49 inputs](verification/bound224.sha256) | [9 declarations](verification/build224.txt) |
| Four systems | [368 inputs](verification/four.sha256) | [6 declarations](verification/buildFour.txt) |
| Refined systems | [1,128 inputs](verification/probe.sha256) | [14 declarations](verification/buildProbe.txt) |

The lists overlap. The last two are the original manifests. The 224 list selects the library files, configuration and `Audit30.lean` from the historical manifest. It omits unrelated audit and generation scripts, including a subsequently changed `AuditCharts.lean`. The text extracts retain the build result and reported axioms. Two unused-variable warnings in the refined build involved `OuterJoin` and `TripleResidual`. These records come from prior incremental builds. Preparing this release did not run a new Lean build or an external proof comparator.

The five additional files [TenRemainder17](NLA/MF01/TenRemainder17.lean), [TenChart17](NLA/MF01/TenChart17.lean), [TenDigits17](NLA/MF01/TenDigits17.lean), [TenSlice17](NLA/MF01/TenSlice17.lean) and [TenTable17](NLA/MF01/TenTable17.lean) were checked individually in the working environment. They are outside the three joint reports. To check them separately, use `lake build NLA.MF01.TenRemainder17 NLA.MF01.TenChart17 NLA.MF01.TenDigits17 NLA.MF01.TenSlice17 NLA.MF01.TenTable17`. The last untested experimental elimination and a statement-only placeholder were excluded.

See [contribution tasks](../CONTRIBUTING.md) for the remaining proof obligations.
