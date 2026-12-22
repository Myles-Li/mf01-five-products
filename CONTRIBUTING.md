# Help formalize the five-product upper bound

We invite Lean contributors and mathematical reviewers. A useful first contribution can be a single lemma, a smaller certificate, a correction to a case split or an independently reproduced computation. No central assignment is required. Please mention your chosen pair and lemma in an issue to help others avoid duplication.

## The target

Keep the hypotheses of [`MF01.bound224`](lean/NLA/MF01/Bound224.lean), with `a * b ≤ 165` as conclusion. The hypotheses range over all programs in [Definitions](lean/NLA/MF01/Definitions.lean). The orders are **lower bounds** expressed by divisibility, and the two orientations are both covered.

The following entry points cover different levels of the reduction.

1. [`MF01.strict_four`](lean/NLA/MF01/StrictFour.lean) leaves four `Candidate` propositions. Excluding any one of them is sufficient for that branch, even if the proof uses a different prime.
2. [`MF01.strict_probe`](lean/NLA/MF01/StrictProbe.lean) retains stronger constraints. If a proof needs extra information from an actual program, derive it at the appropriate upstream statement. Do not assume every solution of the necessary equations is realizable.

3. [`MF01.Fibre.strict176`](lean/branch176/Joined.lean) retains those constraints and excludes the seven exceptional parameters in the separated, unequal-value chart. [`strictMatrix`](lean/branch176/Matrix176.lean) shows how the two missing matrix proofs would connect to the real-program statement.

## Suggested contributions

| Pair | First concrete task | Reference |
| --- | --- | --- |
| $(10,17)$ | Use `MF01.LastGate.Ten17.chart_of_candidate` to study the residual chart. Alternatively formalize one of the zero slices in characteristic 13. | [TenChart17](lean/NLA/MF01/TenChart17.lean) · [score 170](supplement/agent_cross/q4_170/MIGRATION.md) |
| $(11,16)$ | Construct `Presents` for the actual arrays or verify the six finite sweeps for `Certified`. | [Matrix interface](lean/branch176/Matrix176.lean) · [finite checks](lean/branch176/Finite176.lean) · [original calculation](supplement/agent_cross/q4/FULL176.md) |
| $(12,14)$ | On the distinct cubic branch, compute the leading term of the second probe in its moving coordinates. Check the common homogeneous root against the first probe. | [TwinsProbeTest](lean/NLA/MF01/TwinsProbeTest.lean) · [TwinsMovingProbe](lean/NLA/MF01/TwinsMovingProbe.lean) · [local calculation](supplement/agent_gate/PAIR168_DIFF.md) |
| $(13,13)$ | Check a family in the lifting argument, including the range $-1<\nu(g)<0$ when the ends coalesce. | [Case index](supplement/MAP169.md) · [negative valuations](supplement/agent_gate/NEGATIVE169.md) |

A cross-cutting task is to formalize the determinant-10 obstruction in [the 22-identity certificate](supplement/audit_frob13_relations.py). The multiplication matrices only need a common evaluation vector. Pairwise commutation is unnecessary.

## What makes a pull request easy to review

- State the mathematical implication, the exact hypotheses, and the file that uses it. List any cases still outstanding.
- Build the changed module with the [pinned Lean environment](lean/README.md). Include the output of `#print axioms` for the new theorem. Keep the proof kernel-checkable without extra axioms, `sorry`, `admit` or `native_decide`.
- For computation, give a deterministic checker and the precise statement it checks. Explain division by parameters, exceptional fibres, extension fields and any precision loss.
- Keep prior archive hashes intact when adding new work. Use `python -B verify.py --skip-integrity` in a modified checkout and identify the base revision. Release manifests describe frozen versions.
- For a correction, a minimal counterexample or the first invalid inference is particularly valuable. Chinese or English reports are welcome.

Contributions use the [project licenses](README.md#license). Disclose substantive AI assistance and describe what was checked. Please do not include local account names, access credentials, dependency caches or executables.
