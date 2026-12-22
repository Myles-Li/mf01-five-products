# How to review the upper-bound argument

The [preprint](paper/main.pdf) gives the argument in English. The linked derivations in this supplement are in Chinese. The appendices, computations and case proofs belong to the claim. This guide distinguishes the facts needed at each handoff. A proof gap in even one reachable branch would affect the upper claim.

## 1. Read the hypotheses in the right order

1. A qualifying polynomial fixes both endpoints. The derivative has order at least $a-1$ and $b-1$ there. Since the degree is at most 32, $a+b\le33$. Reflecting the input and changing the output sign lets us sort the orders.
2. If $ab>165$ then $a+b\ge26$. The polynomial has degree at least 25. The first missed degree doubling would cap the degree at 24. Thus every gate doubles and the final output has degree 32.
3. [Normal form](supplement/NORMAL_FORM.md) derives six high-coefficient conditions and three common-root equations. Sections 4 and 10 of the preprint use only the necessary implications. In the real problem the root comes from a square. Algebraic transfer retains the product equations and all stipulated nonzero factors. Residue-field arguments must allow projective roots at zero and infinity.
4. [StrictSix](lean/NLA/MF01/StrictSix.lean) and [StrictFour](lean/NLA/MF01/StrictFour.lean) account for $(7,24),(8,21),(9,19)$ and both orientations. The [high-sum audit](supplement/agent_gate/AUDIT_HIGH.md) gives a mathematical alternative. No exclusion of exact pairs alone would suffice. Every threshold means **at least** the stated multiplicities.

## 2. Follow the four outstanding branches

| Branch | Required implication | Where to inspect it |
| --- | --- | --- |
| $(10,17)$ and $(11,16)$ | An actual solution normalizes to an integral polynomial at 13. After reduction its endpoints have distinct values and keep their orders. | [Collision](supplement/INFINITY27.md) → [finite case](supplement/FINITE27.md) → [equal values](supplement/FINITE27_EQUAL.md) → [order changes](supplement/FINITE27_OVERLAP.md) |
| Same two pairs | After scaling, every candidate satisfies polynomial row identities. Handle the zero scaling slice separately. Remove all powers of denominator factors before inverting anything. | [Score 170](supplement/UPPER169.md) · [score 176 and optional 180](supplement/UPPER170.md) · [replay logic](supplement/REPLAY27.md) |
| $(13,13)$ | The gap parameter is independent. Treat the unit degree-25 coefficient before using the common sextic test. Then exhaust the four remaining root configurations. | [Balanced case map](supplement/MAP169.md) · [sextic test](supplement/FROB13.md) · [negative valuations](supplement/agent_gate/NEGATIVE169.md) |
| $(12,14)$ with coalescing endpoints | A nontrivial residual sextic must satisfy the lifting equations with the actual order-12 perturbation. | [Collision index](supplement/agent_cross/INF168_INDEX.md) · [triple-root audit](supplement/agent_cross/AUDIT_TRIPLE168.md) |
| $(12,14)$ with distinct endpoints and equal reduced values | For square sextics split by the two root multiplicities. For other sextics reduce the unit case first, then test the three remaining families, including intersections. | [Equal-value index](supplement/agent_gate/FINITE168_INDEX.md) · [ten square cases](supplement/agent_gate/FINITE168_SQUARE_INDEX.md) |
| $(12,14)$ with distinct endpoints and distinct reduced values | Derive the 17 equations before dividing by any last-gate quantity. Verify the seven row identities and exclude every denominator root. | [Entry](supplement/FIRST168.md) → [leading coefficient](supplement/A0Q168.md) → [matrix](supplement/SCALAR168.md) → [row tests](supplement/END168.md) → [fixed fibres](supplement/PRIME168.md) and [two small cases](supplement/SCALAR_SMALL168.md) |

The proofs for different pairs reuse coefficient calculations. Check the hypotheses anew at each reuse. In particular the gap relation for $(13,14)$ cannot be imposed on $(13,13)$, and the order-12 perturbation cannot be discarded for $(12,14)$.

### What Lean excludes at score 176

The [v1.2 supplement](lean/branch176/README.md) derives a normalized quintic from the separated chart when residue values differ. It handles the singular scaling slice and excludes all seven exceptional values of $T$ over arbitrary characteristic-13 fields. The [surviving point at $T=7$](lean/branch176/Negative.lean) shows why an argument using the six high equations alone would fail.

For ordinary parameters, [`incompatible`](lean/branch176/Finish.lean) gives a contradiction from six explicit recovery equations. [`Presents` and `Certified`](lean/branch176/Matrix176.lean) isolate the missing derivation for the actual matrix. The [v1.1 computation](supplement/agent_cross/q4/FULL176.md) can be replayed outside Lean. Its historical notes describe the status at the time of writing. Equal residue values and the other three thresholds still require exclusion.

### A separate finite-parameter check

The repaired [Hankel pairing](supplement/ORDINARY27_HANKEL.md) and [RHS systems](supplement/ORDINARY27_RHS.md) test a related intermediate argument. The 39 systems cover the prime field for one normalized parameter. The main sum-27 argument above also needs the extension-field calculation. The [v1.1 inventory](supplement/cert_hankel27/README.md) lists the data and their origin.

## 3. Prioritize these points in an independent audit

- **Precision in the last product.** Use [L4_FIX](supplement/L4_FIX.md), [the detailed patch](supplement/agent_five/L4_PATCH.md) and [Section 5.2 of the sum-27 triple-root argument](supplement/TRIPLE27_START.md). A late quartic coefficient can amplify an error after division. Earlier statements that nonvanishing alone suffices are superseded. Files inside `agent_five/before_l4/` are historical comparisons only.
- **Balanced triple roots.** The ratio in the old leading-term argument need not be $-1$. Use the [weight-eight correction](supplement/TRIPLE169_EIGHT.md) and [finite triple-root index](supplement/TRIPLE169_FINITE_MAP.md).
- **Singular equal-value fibres.** Use the corrected [A, B, E and unit audit](supplement/agent_gate/AUDIT_FINITE168_NONSQUARE.md) and [C audit](supplement/AUDIT_C168.md). A determinant proved nonzero off a rank drop cannot be used on it.
- **Distinct values.** The two division-free identities of [FIRST168](supplement/FIRST168.md) replace earlier arguments restricted to a unit last-gate root. For $b=4,10$ use the 17-equation small matrices. The eleven-column alternative assumes more.
- **Exactness.** Each modular contradiction must hold over the algebraic closure or be combined with a proof that the untested extension-field points cannot occur. The terminal gcd and row certificates handle different parts of this obligation.

## 4. Interpret the files

[STRICT168](supplement/STRICT168.md) is the final assembly. Numbers in file names can be scores under exclusion or intermediate bounds. For example, the score-170 argument is in `UPPER169.md`. Earlier status paragraphs describe what was known at that step. Labels such as “audit” indicate an internal check, sometimes through a different implementation. They do not imply external review.

The symbols $a,b$ name endpoint orders in the main statement. Local series calculations reuse them for coefficients. In the final scalar computation $s=b-2$, where $b$ is the second nonconstant reversed square-root coefficient. The variables $Z,z,d_0$ describe separations in different affine coordinates. A bar denotes reduction. A nonzero number in characteristic zero may have zero residue.

For a reproducible objection, identify the branch, the first implication in doubt, the required precision or unit assumption and a witness if available. [Open a review issue](https://github.com/Myles-Li/mf01-five-products/issues/new/choose).
