# Reproducing the calculations

Work from the root of a fresh [v1.3 checkout](https://github.com/Myles-Li/mf01-five-products/tree/v1.3). Keep Python and C++ assertions enabled. Avoid `-O`, `PYTHONOPTIMIZE` and `NDEBUG`. The reference environment uses Python 3.13.7 and python-flint 0.9.0 on Windows x64. The lightweight verifier requires Python 3.11 or later. The standard checks require no third-party packages. The appendix dependency file includes the algebra dependency. The full native checks were developed with MSVC.

## Check in stages

| Command | What it checks | What remains |
| --- | --- | --- |
| `python -B verify.py --integrity-only` | Release hashes, required appendix and branch inputs, and the three base Lean manifests | All mathematics and compilation |
| `python -B verify.py` | Also checks the seven minimal thresholds, exact lower certificate, saved prime fibres and two small matrices | Generation of matrices, all large row identities and the lifting proofs |
| `python -B verify.py --appendix` | Also compares the packed Hankel data to archived tables and checks 39 RHS systems | Rank recomputation, regeneration and the main row identities |
| `python -B verify.py --algebra` | Adds an interval construction, 22 sextic multiplier identities, selected triple-root corrections, all three sum-27 input and terminal checks and two scalar back-substitutions | Full polynomial matrix identities, reconstruction of saved scalar inputs and review of the proof |
| `python -B scripts/replay168.py` | Regenerates the 17 equations, interpolation samples, scalar matrix and prime fibres, then checks the exceptional cases and endpoints | Seven large row identities and the case reductions |
| `python -B scripts/replay168.py --rows` | Adds the seven full row identities in the distinct-value case | Other branches and mathematical review |

For the algebra layer, install the pinned package in a fresh environment.

```sh
python -m venv .venv
# Activate .venv using the command for your shell
python -m pip install -r requirements.txt
python -B verify.py --algebra
```

The programs fail on assertion or process errors. A message in `terminal168.py` reminds you to handle the exceptional roots separately. The other scripts account for those roots. The [Lean instructions](lean/README.md) are independent of these commands.

## Seven parameters in the 176 branch

`python -B verify.py` checks the embedded branch inventory, the eleven original coefficient blocks used in the proof and the exceptional factorization. To check just those inputs, run the first command below. The second runs negative controls. The third requires `requirements.txt` and rebuilds 544 generated files in a temporary directory.

```sh
python -B lean/branch176/inspect_inputs.py supplement
python -B scripts/test_branch176.py
python -B lean/branch176/regenerate.py
```

The [Lean build and kernel replay](lean/branch176/README.md#reproduction) check 34 new modules against the pinned base. The [optional native replay](lean/branch176/README.md#optional-reconstruction-and-external-checks) separately tests the polynomial matrix. Neither test alone discharges the two missing Lean hypotheses.

## Lower bound and sextic obstruction

- [verify156.py](supplement/verify156.py) uses the decimal [centre](supplement/centre156.txt) as rational input. It checks existence in a radius $10^{-50}$ box, the signs of the first surviving jets and the nine possible derivative coefficients. An approximate inverse is only a witness generator. The inequalities are checked with integers. [gate_audit156.py](supplement/gate_audit156.py) instead uses interval arithmetic at the factors.
- [audit_frob13_relations.py](supplement/audit_frob13_relations.py) multiplies out the 22 stored [identities](supplement/frob13_relations.json.gz) directly. Expected output includes 44 spanning monomials and determinant 10 in characteristic 13. The remaining sextic classification is a separate argument.

## Hankel and RHS appendices

Use **v1.1 or later**. Version 1.0 passed its listed-file check even though these appendices were missing data. The [data inventory and provenance](supplement/cert_hankel27/README.md) describe the recovery. The six high equations are shared with other work on sum 27. This calculation handles 13 values of one parameter in each case. The [general elimination below](#sum-27-polynomial-matrices) uses different matrices and covers extension-field parameters.

From the root, activate a clean Python environment (tested with Python 3.13.7, NumPy 2.3.2 and python-flint 0.9.0) and run

```sh
python -m pip install -r requirements-appendix.txt
python -B verify.py --appendix
python -B scripts/test_appendix.py
```

The first verifier includes the standard checks and both appendix commands below. The regression tests use disposable copies. They reject incomplete inventories, missing and corrupted files, and a wrong solution even when its test checksum is updated. The normal verifier needs no site-specific directory or compiler.

To run the two original entry points separately, change to the `supplement` directory.

```sh
cd supplement
python -B verify_ordinary27_hankel.py
python -B audit_rhs27.py
```

| Command in `supplement/` | Starting point and expected result |
| --- | --- |
| `python -B verify_ordinary27_hankel.py` | Uses NumPy and python-flint to regenerate indexing from the reference tables, compare the packed basis, keys, coefficients and both pivot lists, and check the counts. No fresh rank computation. Expect degree bounds 25,831, 30,529 and 29,178. |
| `python -B audit_rhs27.py` | Uses NumPy alone to check the 39 matrix equations by integer multiplication and test the three exceptional points. Expect `13 identities verified` once per case. |
| `python -B audit_pack27.py` | Independent NumPy and python-flint check of the six selected ranks. It computes determinants and tests the remaining rectangular blocks for zero. This uses more CPU and memory. |
| `python -B audit_ordinary27_hankel.py` | Independent construction of the three $(1,12)$ minors from the reference tables. Expected determinants modulo 13 are 5, 4 and 7. |

### Optional reconstruction from the equations

The native paths use an **x64 MSVC developer shell on Windows with AVX2**, with the appendix environment active. Run from `supplement/`. Each invocation compiles from source, uses a fresh temporary directory and removes it on exit. Do not put old executables or tables in the checkout. Each command accepts case numbers at the end, e.g. `--ranks 1` for score 180. Cases 2 and 3 correspond to 176 and 170.

| Flags for `python -B verify_ordinary27_hankel.py` | Additional work |
| --- | --- |
| `--ranks` | Starting with the archived moments, reconstruct the lookup table and recompute ranks at all 13 finite values and at infinity per case. |
| `--rebuild` | Starting with the equations, generate the base, trace, relative multiplication tables, recurrence and moments. Compute ranks at $(1,12)$ and $(0,1)$ and check the selected finite minor by a second implementation. Compare the regenerated data with the release. |
| `--rebuild --ranks` | Rebuild the data and check all 42 ranks. |
| `--rebuild --ranks --rhs` | Also regenerate all 39 RHS solutions, compare with the archives, regenerate the seven required columns separately, check the top layer and rerun the identities. |

For a full run of **these appendices**, only the combined command is needed.

```sh
python -B verify_ordinary27_hankel.py --rebuild --ranks --rhs
cd ..
```

Budget many minutes on one CPU core and allow 1 GiB each of temporary disk and available memory for the native modes. Times vary with host load. [The version notes](CHANGELOG.md) state what was exercised. No GPU, paid service or research cache is required. The older individual generation commands depended on a sequence of intermediate files. The combined command runs that sequence in isolation. None of these commands verifies the entire argument for 165.

## Sum-27 polynomial matrices

Run in an **x64 MSVC developer shell** with AVX2 support and the Python environment active. Use a disposable checkout for research scripts that generate files. The replay below isolates generated matrices in a temporary directory.

```sh
cd supplement
python -B replay27.py full
cd ..
```

An optional final argument `1`, `2` or `3` restricts the run to score 180, 176 or 170. The modes `terminal` and `ends` skip the middle polynomial matrix identities. A successful `full` run must report all columns through the indicated coefficient, starting at zero.

| Score | Coefficient file | Columns | Last index | Eliminant / regular degrees |
| --- | --- | ---: | ---: | ---: |
| 180 | [final.coeff](supplement/agent_gate/final.coeff) | 2373 | 26675 | 16533 / 16418 |
| 176 | [final.coeff](supplement/agent_cross/q4/final.coeff) | 2342 | 31188 | 19159 / 19052 |
| 170 | [final.coeff](supplement/agent_cross/q4_170/final.coeff) | 2342 | 29795 | 18390 / 18292 |

The three runs share code. The [earlier complete run](supplement/row-checks-27.txt) records about 950 seconds in total for the native identity checks. Scores 170 and 176 are the required branches. Score 180 checks an overlapping case.

## Distinct values for orders 12 and 14

Use the same developer shell. Allow several gigabytes for scratch space. The interpolation and fixed fibres use AVX2. The additional full row check requires **AVX-VNNI**. It may take many minutes on a single CPU core. The wrapper creates a temporary working directory and recompiles the checkers from source.

```sh
python -B scripts/replay168.py --rows
```

To resume after rebuilding a matrix separately, supply `--matrix PATH_TO_SCALAR_BIN`. This skips matrix generation, uses the archived metadata and requires the exact SHA-256 below. The default workflow needs no external data file.

1. [The reduction plan](supplement/scalar168/plan2.txt) fixes row choices. The 42 conjugate pairs reconstruct the polynomial matrix. Its 221,163,452 bytes have SHA-256 `e4df6dccc9ce3fcb0e609c87187e9c8edfdb1e89bc3c2a4f6ed796ff1d8765f9`.
2. [The scalar certificate](supplement/scalar168/final.coeff) has 14 padded segments, each of length 56,237. The first polynomial is the eliminant, the second is auxiliary, and the next twelve are six denominators and six numerators. Coefficients are bytes in ascending powers of $s=b-2$.
3. The direct row check passes 227 as the extra degree allowance and supplies **no truncation limit**. Expect seven identities across 3,026 columns through coefficient 36,557. The [archived run](supplement/scalar168/repair.log) used a tail-repair variant. All seven correction factors were 1. See [the equivalence argument](supplement/END168.md).
4. Expect degrees 36,247 and 36,182 before and after stripping denominator factors. The endpoint gcd has degree 75 and divides the required nonzero quantity. The exceptional parameter support is $0,3,4,5,6,10,11,12$. Two cases require additional matrices, with determinant 3 at 4 and a disagreement of 3 versus 2 at 10.

## Boundaries and provenance

The full native runs above check particular polynomial identities. They do not replay every local valuation calculation. Use [the proof guide](PROOF_GUIDE.md) for the separate case arguments and entry points. Earlier Chinese notes assume that the current directory is the original research root. In this archive that directory is `supplement/`. Activate the Python environment instead of setting the historical `tmp/deps` path. Create `supplement/tmp` if using the individual compilation recipes. Some optional search and exploration programs require NumPy, SciPy or SymPy and intermediate data regenerated by the surrounding notes. The release checkers do not depend on those searches.

[CHANGELOG.md](CHANGELOG.md) separates the checks repeated for release from historical runs. [SHA256SUMS](SHA256SUMS) records the distributed files other than itself. A hash establishes byte identity and does not establish the correctness of a computation.

For maintainers, stage the intended files in the Git checkout, run `python -B scripts/release.py --write-manifest`, stage `SHA256SUMS` and `lean/branch176/SHA256SUMS`, and commit. Create a single-directory ZIP with `git archive`. Use `python -B scripts/release.py --check-zip FILE.zip` against the same release checkout, then run the checks above in a new extraction. The manifest writer reads the tracked file contents in the working tree. It rejects missing appendix records even when generating a new manifest.

## Rebuild the preprint

With Tectonic on your PATH, run the following commands from the repository root. They leave the distributed PDF intact.

```sh
python -B paper/fetch_style.py
python -B paper/build.py --output rebuilt.pdf
python -m pip install -r paper/requirements.txt
python -B paper/check_pdf.py rebuilt.pdf
```

See [the build instructions](paper/BUILD.md) for the pinned official style, offline builds, PDF checks and visual inspection. Typesetting and checking the calculations are separate steps.
