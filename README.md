# Endpoint contact with five nonscalar multiplications

[Read the preprint (PDF)](paper/main.pdf) · [Reproduce the calculations](REPRODUCE.md) · [Continue the Lean proof](CONTRIBUTING.md) · [Review the argument](PROOF_GUIDE.md)

How flat can a polynomial be at both ends of an interval if we can afford only five products? For matrix polynomials, each product can mean a costly matrix multiplication.

Start with $1,x$, allow free real linear combinations, and reuse any previous result. For a polynomial fixing $-1$ and $1$, let $a$ and $b$ be the orders of vanishing of $p+1$ at $-1$ and $p-1$ at $1$, respectively. The contact capacity $\mathcal C_5$ is the largest product $ab$.

[N. Sahraneshinsamani’s earlier work](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202) gives the exact four-product capacity 60 and a five-product upper bound of 238. Here we construct a monotone five-product example, prove an upper bound of 224 in Lean and present a sharper argument for review.

| Result | Evidence in this release |
| --- | --- |
| $\mathcal C_5\ge156$ | A strictly increasing degree-32 polynomial with orders $(12,13)$. An exact rational certificate proves existence and monotonicity. A second interval computation verifies the construction. |
| $\mathcal C_5\le224$ | An unconditional Lean theorem for all legal programs, [`MF01.bound224`](lean/NLA/MF01/Bound224.lean). |
| $\mathcal C_5\le165<168$ | **Computer-assisted claim for review.** It uses the linked mathematical supplement and exact certificates. Four exclusions remain open in Lean. |

The sharp value is unknown. This work addresses the endpoint subproblem in [Open Problems in Numerical Linear Algebra, MF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-01/README.md). The full problem asks for uniform approximation bounds depending on the gap and the multiplication budget. No claim about optimizer or training speed follows here.

## Why these numbers?

For example, $p(x)=(3x-x^3)/2$ has zero first derivative at both ends and nonzero second derivatives there. Its orders are $(2,2)$ and its score is 4. Composing a polynomial with its mirror $-p(-x)$ gives order $ab$ at each end. This explains the product in the definition.

The construction makes 23 Taylor coefficients vanish and uses a contraction argument to certify a nearby exact solution. In the other direction, a score above 165 forces degree 32. Each multiplication must then double the degree. Reading the last two products backwards gives algebraic constraints that can be tested at a finite list of thresholds. See [the proof guide](PROOF_GUIDE.md) for the argument and its dependencies.

## The v1.3 preprint

The [13-page preprint](paper/main.pdf) keeps the original proofs and both appendices. Section 12 describes the partial Lean results from v1.2. The PDF now links directly to the corrected supplement and the Lean files in this release. [Rebuild it from LaTeX](paper/BUILD.md) or [compare earlier versions](CHANGELOG.md).

## Lean progress in v1.2

Lean rules out [seven exceptional parameters](lean/branch176/README.md) in the $(11,16)$ case. The score $11\cdot16=176$ gives the branch its name. The proof works over every field of characteristic 13 when the two endpoints and their values remain distinct after reduction.

One example explains why the last step matters. At $T=7$, a point passes all six initial equations. The [last three equations](lean/branch176/Last7.lean) rule it out. The ordinary parameters still require a formal proof connecting the large matrix calculations to the polynomial equations. Cases with equal residue values also remain open.

## Retained from v1.1

Two historical checks for endpoint orders adding to 27 relied on files absent from v1.0. The [corrected supplement](supplement/cert_hankel27/README.md) includes the missing data and a route to regenerate them from the equations. You can now check all 39 prime-field systems without compiling C++. This packaging correction leaves the paper, the bounds and the Lean sources unchanged.

## A first check

Download the [versioned source archive](https://github.com/Myles-Li/mf01-five-products/releases/download/v1.3/mf01-five-products-v1.3.zip), extract it and run from the repository root with Python 3.11 or newer.

```sh
python -B verify.py
```

The Python verifier uses the standard library. It checks the recorded file hashes and the branch inputs against the original coefficients, enumerates the minimal pairs, proves the finite inequalities for the construction and checks saved data for exceptional fibres. It does **not** verify the entire upper argument. For the Lean checks, follow [the build and replay instructions](lean/branch176/README.md#reproduction). [The reproduction guide](REPRODUCE.md) explains how to rebuild the large polynomial matrices and what still needs mathematical review.

For the repaired appendices, use the following in a fresh Python environment. See [the check levels and native rebuild](REPRODUCE.md#hankel-and-rhs-appendices) for the distinction between comparing tables, checking identities and regenerating the data.

```sh
python -m pip install -r requirements-appendix.txt
python -B verify.py --appendix
```

## Help finish the formalization

> *I need someone to Lean on*

The existing proof [`MF01.strict_four`](lean/NLA/MF01/StrictFour.lean) forces any violation of 165 into one of four necessary systems. [`MF01.strict_probe`](lean/NLA/MF01/StrictProbe.lean) supplies further constraints. The thresholds are lower bounds on the two orders.

| Open pair | A useful starting point |
| --- | --- |
| $(10,17)$ | Check the reduction to the ordinary characteristic-13 case or develop the alternative characteristic-17 route. |
| $(11,16)$ | Derive the [evaluation column and six row combinations](lean/branch176/Matrix176.lean), or handle equal residue values. |
| $(12,14)$ | Derive a contradiction from the two common-root tests, or check the distinct-value elimination. |
| $(13,13)$ | Treat the balanced sextic families with the endpoint gap as an independent parameter. |

We welcome **small Lean proofs, independent mathematical audits and counterexamples**. [Choose a task](CONTRIBUTING.md) or [open an issue](https://github.com/Myles-Li/mf01-five-products/issues/new/choose). A proof of one reusable lemma is a useful contribution.

## Reading and citing

- [English preprint](paper/main.pdf) and [LaTeX source](paper/main.tex). The [original preprint](https://github.com/Myles-Li/mf01-five-products/releases/tag/v1.0) remains available. Use v1.1 or later for the complete Hankel data.
- [English proof guide](PROOF_GUIDE.md) and [Chinese mathematical supplement](supplement/STRICT168.md). The detailed case proofs are part of the upper claim. Earlier numerical bounds in the notes refer to intermediate stages.
- [Lean package and archived checks](lean/README.md). No complete formalization or external peer review is claimed.
- [Citation without a personal byline](CITATION.bib) and [version history](CHANGELOG.md).

OpenAI Codex assisted with mathematical investigation, proof drafts, verification programs, Lean development and editing. Multiple implementations here are internal cross-checks.

## License

- Original programs, Lean sources, code examples and computational data (including [the Hankel certificates](supplement/cert_hankel27/)) use the [MIT License](LICENSE). Retain the copyright and permission notices when redistributing copies or substantial portions.
- The original manuscript, its LaTeX text, figures and explanatory prose, including the Markdown documentation, use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the work by title and version, link to [the source](https://github.com/Myles-Li/mf01-five-products/tree/v1.3) and the license, preserve existing credit and note changes.
- The [template helpers](paper/STYLE-LICENSE) retain their MIT notice. The [official JMLR style](paper/BUILD.md#style-and-permissions) is obtained separately under its own terms.
- Third-party material, quotations and external dependencies retain their original terms. The project licenses cover our original contributions only.
