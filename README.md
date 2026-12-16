# Endpoint contact with five nonscalar multiplications

[Read the preprint (PDF)](paper/main.pdf) · [Reproduce the calculations](REPRODUCE.md) · [Continue the Lean proof](CONTRIBUTING.md) · [Review the argument](PROOF_GUIDE.md)

How flat can a polynomial be at both ends of an interval if we can afford only five products? Start with $1,x$, allow free real linear combinations, and reuse any previous result. For a polynomial fixing $-1$ and $1$, let $a$ and $b$ be the orders of vanishing of $p+1$ at $-1$ and $p-1$ at $1$, respectively. The contact capacity $\mathcal C_5$ is the largest product $ab$.

| Result | Evidence in this release |
| --- | --- |
| $\mathcal C_5\ge156$ | A strictly increasing degree-32 polynomial with orders $(12,13)$. An exact rational certificate proves existence and monotonicity. A second interval computation verifies the construction. |
| $\mathcal C_5\le224$ | An unconditional Lean theorem for all legal programs, [`MF01.bound224`](lean/NLA/MF01/Bound224.lean). |
| $\mathcal C_5\le165<168$ | **Computer-assisted claim for review.** It uses the linked mathematical supplement and exact certificates. Four exclusions remain open in Lean. |

The sharp value is unknown. This work addresses the endpoint subproblem in [Open Problems in Numerical Linear Algebra, MF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-01/README.md). The full problem asks for uniform approximation bounds depending on the gap and the multiplication budget. No claim about optimizer or training speed follows here.

## Why these numbers?

For example, $p(x)=(3x-x^3)/2$ has zero first derivative at both ends and nonzero second derivatives there. Its orders are $(2,2)$ and its score is 4. Composing a polynomial with its mirror $-p(-x)$ gives order $ab$ at each end. This explains the product in the definition.

The construction makes 23 Taylor coefficients vanish and uses a contraction argument to certify a nearby exact solution. In the other direction, a score above 165 forces degree 32. Each multiplication must then double the degree. Reading the last two products backwards gives algebraic constraints that can be tested at a finite list of thresholds. See [the proof guide](PROOF_GUIDE.md) for the argument and its dependencies.

## A first check

Download the [versioned source archive](https://github.com/Myles-Li/mf01-five-products/archive/refs/tags/v1.0.zip), extract it and run from the repository root with Python 3.11 or newer.

```sh
python -B verify.py
```

This uses the standard library. It checks the recorded file hashes, enumerates the minimal pairs, proves the finite inequalities for the construction and checks saved data for exceptional fibres. It does **not** verify the entire upper argument. [The reproduction guide](REPRODUCE.md) explains how to rebuild the large polynomial matrices and what still needs mathematical review.

## Help finish the formalization

> *I need someone to Lean on*

The existing proof [`MF01.strict_four`](lean/NLA/MF01/StrictFour.lean) forces any violation of 165 into one of four necessary systems. [`MF01.strict_probe`](lean/NLA/MF01/StrictProbe.lean) supplies further constraints. The thresholds are lower bounds on the two orders.

| Open pair | A useful starting point |
| --- | --- |
| $(10,17)$ | Check the reduction to the ordinary characteristic-13 case or develop the alternative characteristic-17 route. |
| $(11,16)$ | Share the sum-27 reduction and formalize the exceptional parameter slices. |
| $(12,14)$ | Derive a contradiction from the two common-root tests, or check the distinct-value elimination. |
| $(13,13)$ | Treat the balanced sextic families with the endpoint gap as an independent parameter. |

We welcome **small Lean proofs, independent mathematical audits and counterexamples**. [Choose a task](CONTRIBUTING.md) or [open an issue](https://github.com/Myles-Li/mf01-five-products/issues/new/choose). A proof of one reusable lemma is a useful contribution.

## Reading and citing

- [English preprint](paper/main.pdf) and [LaTeX source](paper/main.tex). The PDF links to files in tag `v1.0`.
- [English proof guide](PROOF_GUIDE.md) and [Chinese mathematical supplement](supplement/STRICT168.md). The detailed case proofs are part of the upper claim. Earlier numerical bounds in the notes refer to intermediate stages.
- [Lean package and archived checks](lean/README.md). No complete formalization or external peer review is claimed.
- [Citation without a personal byline](CITATION.bib) and [version history](CHANGELOG.md).

The starting point is [N. Sahraneshinsamani’s four-product result and five-product bound](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202). OpenAI Codex assisted with mathematical investigation, proof drafts, verification programs, Lean development and editing. Multiple implementations here are internal cross-checks.

## License

Original software, Lean sources and computational data use the [MIT License](LICENSE). The manuscript and original explanatory text use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the work by title and version with a link to the project. Dependencies retain their own licenses.
