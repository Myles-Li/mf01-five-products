# Seven exceptional parameters in the five-product sign problem

> *I need someone to Lean on*

[`strict176`](Joined.lean) rules out all seven exceptional parameters in the separated, unequal-value part of the $(11,16)$ branch over any field of characteristic 13. [`incompatible`](Finish.lean) also rules out every normalized candidate that satisfies the six scalar recovery equations. The two matrix obligations needed to obtain those equations remain open in Lean.

This v1.2 proof supplement extends [MF-01 Five Products v1.1](https://github.com/Myles-Li/mf01-five-products/tree/v1.1), commit `d47b984923dd21b48ec1db316ca7de127bd8b0ed`. It preserves the scope of the [upstream problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CATALOG.md). It makes no claim about runtime improvements for matrix optimizers.

## Scope of the result

Starting from $1,x$, allow arbitrary real linear combinations, reuse of previous results and up to five products. For $p(-1)=-1$ and $p(1)=1$, let $a,b$ be the orders to which $p+1$ vanishes at $-1$ and $p-1$ vanishes at $1$, respectively. The contact score is $ab$. The label **176** refers to $11\cdot16$. The formal hypotheses are divisibilities, so larger orders are allowed.

[N. Sahraneshinsamani's work](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202) gives the four-product value 60 and a five-product bound of 238. The v1.1 materials distinguish a construction attaining 156, the unconditional Lean theorem `MF01.bound224` and a computer-assisted argument for 165 awaiting review. This supplement changes the formal coverage within one case. All four systems in `MF01.strict_probe` still require exclusion.

| Statement in `MF01.Fibre` | Exact scope |
|---|---|
| [`seven`](Seven.lean) | If $zg\ne0$ and the normalized polynomial satisfies `FullRows`, its parameter $T$ avoids $0,2,7,8,9,10,12$. |
| [`noTwo` and `refineCore`](Joined.lean) | The singular scaling case is impossible when the endpoint values differ. All five recovery denominators and the exceptional factor are nonzero in the remaining separated, unequal-value case. |
| [`strict176`](Joined.lean) | For every admissible real program with $ab>165$, the alternatives are `LiftFiltered 10 17`, `Refined176`, `ProbeFiltered` or `ContactBalanced`. The second alternative preserves the original witnesses and tests. |
| [`Uni.terminal`](Terminal.lean) and [`incompatible`](Finish.lean) | Ordinary parameters yield a contradiction if the six explicit scalar relations hold. |
| [`Matrix176.strictMatrix`](Matrix176.lean) | Conditional on `Certified` and `Presents` for the same presentation, the $(11,16)$ alternative must have $\theta=0$. Neither array obligation is supplied by this Lean proof. |

## Proof and boundary conditions

**From real programs to a residue field.** The starting point is the v1.1 theorem [`MF01.strict_probe`](https://github.com/Myles-Li/mf01-five-products/blob/v1.1/lean/NLA/MF01/StrictProbe.lean), which strengthens the four thresholds in `MF01.strict_four`. It supplies a valuation ring and a residue field of characteristic 13 in the second alternative. No reduction map from all of $\mathbb R$ to a finite field is used. Residue endpoints can collide, and unequal real values may have equal residues. Those situations remain separate.

In the separated chart the core has separation $1$. The factors $X$ and $(X-1)^3$ divide $D+\theta X^3$. Their product divides it by coprimality. The quotient is a monic quintic with coefficients $A,B,C,D',E'$ after its leading term. [`separate`](Normalize.lean) obtains
$$
X^{11}(X-1)^{16}(X^5+AX^4+BX^3+CX^2+D'X+E')-\theta(X^{26}-2X^{13}).
$$
For $\theta\ne0$ the `Slice` certificate excludes $A=2$ using just the six high equations. Set $z=(A-2)^{-1}$ and $T=z^2(B-3)$. Dilation preserves the full system. With $(c,d,e,g)=(z^3C,z^4D',z^5E',-z^6\theta)$ its output becomes
$$
P=X^{11}(X-z)^{16}Q+g(X^{26}-2z^{13}X^{13}),\qquad
Q=X^5+(1+2z)X^4+(T+3z^2)X^3+cX^2+dX+e.
$$
This derivation requires neither exact contact orders nor extra assumptions about $e,Q(z)$ or membership of $z$ in the prime field.

**Six equations and one surviving point.** Write $S,B$ for the two monic polynomial square-root parts in the row system, $J=B^2-S$, $G=S^2-P$ and $E=G-BL$. Subscripts below denote powers of $X$. [`equations`](Rows176.lean) derives the coefficient recurrences and the six vanishing quantities
$$
J_7,\quad G_{14},\quad G_{15},\quad G_{13},\quad
L_3-\tfrac12 B_7L_4,\quad E_7-B_7E_8.
$$
[`build.py`](build.py) converts the [v1.1 fixed-parameter data](https://github.com/Myles-Li/mf01-five-products/blob/v1.1/supplement/FIXED_T176.md) into direct identities in these six generators. In the original auxiliary variables it recovers the two omitted multipliers by polynomial division and then substitutes back into the original coordinates. The final identities involve no division by an auxiliary coordinate. The exponents below are attached to $T$, not $s=T-1$.

| $T$ | $0$ | $2$ | $7$ | $8$ | $9$ | $10$ | $12$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $j$ in $g^2 z^j$ | 19 | 19 | 16 | 16 | 16 | 23 | 16 |

Each target is a polynomial combination of the six equations. At $T=7$ the target has the additional factor $(1+z)^2$. Since $zg\ne0$, only $z=-1$ can survive. Four [additional combinations](Corner.lean) then force $(c,d,e,g)=(1,9,6,8)$. The [negative control](Negative.lean) proves that these coordinates really satisfy the high recurrences. Discarding them on the strength of those recurrences alone would be invalid.

[`cornerImpossible`](Last7.lean) uses the last three equations on $(u^2,uv,v^2)$ with $(u,v)\ne(0,0)$. The row matrix in the conventions of this supplement is
$$
\begin{pmatrix}0&9&6\\9&2&6\\9&0&5\end{pmatrix}.
$$
The coefficients $(3,6,10)$ and $(5,10,3)$ isolate $u^2$ and $v^2$ respectively in characteristic 13. Both must vanish, which is impossible.

**Ordinary parameters.** The [v1.1 matrix computation](https://github.com/Myles-Li/mf01-five-products/blob/v1.1/supplement/agent_cross/q4/FULL176.md) stores polynomials in $s=T-1$ in `final.coeff`. The six relations in `Uni.Recovered` are $d_0(s)=0$ and $H_i(s)f_i=C_i(s)$ for $f=(z,c,d,e,g)$. Lean numbers the five $H_i$ from 0. The extra `H5` denotes the degree-107 exceptional factor, with multiplicities $17,17,2,3,13,33,22$ at the seven listed values of $T$ in order. [`denominators`](Denominators.lean) verifies the factorizations that justify cancellation.

The generator writes $d_0=H_5m$ with $\deg m=19052$ and obtains representatives for the five coordinates modulo $m$. [`General.last`](General.lean) derives the three quadratic rows directly from the full polynomial system. The [84 arithmetic checks](Data176.lean) verify the factorization, coordinate identities, intermediate reductions and the two final row combinations. These yield $gu^2=gv^2=0$ at every relevant root. There is no assumption that $m$ is square-free or that the determinant is invertible. The numerical degrees and the generator's gcd diagnostic describe the data. The Lean contradiction uses explicit identities.

**What is missing.** [`Matrix176.lean`](Matrix176.lean) specializes polynomial rows over $\mathbf F_{13}[s]$ to any residue field. To apply `strictMatrix` to the actual arrays, both of the following must be proved for one fixed presentation.

1. `Presents` must construct a 2342-entry column $Y$ from the high equations with $MY=0$ and $b_iY=gz^{16}f_i$ for $f=(1,z,c,d,e,g)$. This includes the derivation of the initial relations, the elimination steps and the right-hand rows.
2. `Certified` must exhibit polynomial row combinations of the 2098 rows of $M$ giving $d_0 b_0$ and $H_i b_{i+1}-C_i b_0$ for $0\le i<5$. The coefficients of these six target polynomials use the same Lean definitions as the terminal proof.

[`Checks.certified`](Finite176.lean) reduces the second obligation to finite coefficient equalities. The degrees of the multiplier rows and matrix entries are bounded by 31151 and 37, respectively. The proof covers all 31189 coefficients, including the last 37. No rank argument or division by a parameter-dependent minor is required.

The native replay checks the original arrays. Lean proves the implications from these hypotheses without importing any native verdict. Even a proof of both would leave equal residue values, including the collision case, and the three other thresholds $(10,17),(12,14),(13,13)$. This supplement does not prove the upper bound 165 or solve MF-01.

## Reproduction

Use a fresh checkout or extraction of the full v1.2 release. It contains all witnesses and the unchanged v1.1 certificate inputs. The script `check.sh` expects Bash, GNU grep and the built [base Lean modules](../README.md). Use Lean 4.33.1 and the pinned mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run these commands from the repository root. Keep the same shell for the optional replays below.

```sh
base="$PWD"
cd lean/branch176 || exit 1
sha256sum --quiet -c SHA256SUMS || exit 1
python -B inspect_inputs.py "$base/supplement"
addon="$PWD"
export LEAN_NUM_THREADS=1
(
  cd "$base/lean" || exit 1
  lake exe cache get &&
  lake build NLA.MF01.Bound224 NLA.MF01.StrictProbe &&
  lake env bash -ec 'cd "$1" && bash check.sh' _ "$addon"
)
```

The standard-library Python check binds the witness files to the manifest and compares all eleven used blocks of the original coefficient file, including the shift and exceptional factor. It also works without an argument for inventory checks alone. The first dependency build can be substantial. With a previously built base, the final `lake env` line suffices inside the subshell. The release test used the existing absolute search path of that build and an isolated directory for the new modules. The three baseline source manifests match v1.1. Reserve several GiB of memory and disk space for temporary Lean objects. Allow tens of minutes for the add-on on a single CPU. All generated objects and logs go under `work/` alongside the supplied witness files. Keep its `.spr` and `.vec` inputs.

[`Audit176.lean`](Audit176.lean) prints the top statements and their dependencies. The expected axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. The source files use kernel reduction for the integer checks. The two binary readers generate natural number literals. No Python, C++ or native computation is trusted as a proof. A second control [`detects`](Corrupt.lean) adds one to a multiplier at $T=0$ and proves the altered table fails the identity despite passing its digit bounds.

To replay the compiled declarations against each module's imports, stay in the same built environment and run the following in the extracted add-on. This uses Lean's own kernel a second time. It relies on the imported environment and does not replace independent review.

```sh
export LEAN_NUM_THREADS=1
path=$(cd "$base/lean" && lake env printenv LEAN_PATH) || exit 1
export LEAN_PATH="$path:$PWD/work"
tool="$(lean --print-prefix)/bin/leanchecker"
for f in ./*.lean; do
  name=$(basename "$f" .lean)
  "$tool" -v "$name" || exit 1
done
```

### Optional reconstruction and external checks

The scripts below require Python with assertions enabled. From the repository root install `python -m pip install -r requirements.txt`, then enter `lean/branch176`. The tested versions are Python 3.13.7 and python-flint 0.9.0. Use the `supplement` directory included with v1.2. Regenerate the 20 generated Lean sources and all 524 binary witnesses in an isolated temporary directory and compare every byte.

```sh
python -B regenerate.py
```

Each `.spr` is a sequence of little-endian 32-bit words $16i+c$, with increasing digit indices $i$ and $1\le c\le12$. A monomial of exponents $(a,b,c,d,e)$ has index $a+76(b+15(c+19(d+10e)))$. Each `.vec` uses one residue byte per coefficient, lowest degree first. [`Radix`](Radix.lean), [`Boxes`](Boxes.lean) and [`Uni`](Uni.lean) justify the bounds and zero tests in base $2^{56}$ using the v1.1 digit lemma. The original `final.coeff` has SHA-256 `f4c30abbfc0bbcce5fc62006997a3c1e1b950f8d3a6d3da1ebe2fe23ec71ba81`.

To repeat the native matrix check, use a fresh extraction in an x64 Visual Studio 2022 Developer PowerShell with MSVC, AVX2 and the same Python dependencies. From `lean/branch176` run

```powershell
./replay.ps1
```

This optional step copies the necessary v1.1 sources to `work/agent_cross/q4`, verifies the 36 relations and six targets in both charts, builds `present`, `polymat` and `checkall`, checks six rows across all 2342 columns through coefficient 31188, and runs the original terminal test. It needs additional time and disk space. It does not rerun the certificate search. The source package contains no compiled objects, dependency caches or private logs.

## Provenance and reuse

The original mathematical argument and certificates are credited to [MF-01 Five Products v1.1](https://github.com/Myles-Li/mf01-five-products/tree/v1.1). This supplement adds new direct identities, the surviving-point check, formal reductions and terminal witnesses. OpenAI Codex assisted with the derivations, software, Lean proofs and writing. The checks are internal. There has been no external review of this supplement.

Original Lean and program sources, code snippets and certificate data use the [MIT license](LICENSE). Original explanatory text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the work by title and version, preserve the prior credit, link to the source and license, and indicate changes. External packages and third-party materials retain their own terms.
