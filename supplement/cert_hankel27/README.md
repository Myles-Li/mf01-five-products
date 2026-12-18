# Hankel and right-hand-side data for contact sums of 27

These are **auxiliary calculations** from the investigation of three endpoint pairs. They can be audited on their own. They do not replace the extension-field elimination in [REPLAY27.md](../REPLAY27.md), which uses different coordinates and certificates. The paper and the formal claims are unchanged.

| Case | Score | Minimum orders | Moments | Rank at (1,12) | Rank at (0,1) |
| --- | ---: | --- | ---: | ---: | ---: |
| 1 | 180 | (12,15) | 125,896 | 6,418 | 6,129 |
| 2 | 176 | (11,16) | 125,678 | 6,786 | 6,597 |
| 3 | 170 | (10,17) | 125,795 | 6,682 | 6,563 |

## What is stored

The [inventory](SHA256SUMS) covers 21 project-generated data files. No model data, third-party dataset or executable is required. The inputs come from the six polynomial conditions defined in [the pairing note](../ORDINARY27_HANKEL.md). All field elements use integer representatives from 0 through 12. The index $k$ below runs from 1 to 3 in the order shown.

- **case180.npz, case176.npz, case170.npz** contain the basis, moment keys and coefficients as unsigned bytes and a two-column array of unsigned 16-bit pivot indices at $(p,q)=(1,12)$. Each basis exponent tuple refers to $(z,a,c,e,g)$ with weights $(1,1,3,5,6)$. Stable partition by weight parity gives 7,269 rows and 7,266 columns. A key of weight $w$ takes $1+\lfloor(w-51)/4\rfloor$ consecutive entries from the coefficient stream in ascending powers of $q$.
- **infty1.npy through infty3.npy** give pivot pairs at $(0,1)$ in the same format. All indices start at zero within their parity class. The [independent rank check](../audit_pack27.py) verifies the selected minor and the zero residual block for both specializations.
- **rhs1.npz through rhs3.npz** contain the seven columns of $V$ as a 7,269 by 7 by 15 coefficient array and the solution arrays `x0` through `x12`. The [RHS audit](../audit_rhs27.py) verifies $C(1,q)X=V(q)Y$ at the 13 prime-field values in each case. It also checks the residual candidate points against the polynomial equations. It makes no inference by interpolation to other parameter values.
- **[reference](reference/)** holds the original numerical outputs read by the packer. For each case, `t27_k.txt` records the ordered basis and nonzero top moments, `.hankel` contains one byte per coefficient, and `.1.12.piv` and `.0.1.piv` contain decimal pivot pairs. Only these four files per case are distributed. The archived tables and their packed versions share a source. Comparing them tests packing and indexing. Recomputing them from the equations is a separate test.

## From equations to arrays

The [native replay](../verify_ordinary27_hankel.py) uses a fresh temporary workspace and does not read any research cache. Its four C++ programs are compiled from the distributed sources. Run the commands in [REPRODUCE.md](../../REPRODUCE.md#hankel-and-rhs-appendices).

1. [Trace](../verify_ordinary27_trace.py) constructs `.base` from the five selected equations and invokes [the basis builder](../ordinary27_trace.cpp), which includes [border_rank.cpp](../border_rank.cpp). The checker reads back the basis and functional, checking complementary ranks and annihilation. The `.base` file is generated input.
2. [Relative reduction](../ordinary27_ci45.py) writes the three multiplication tables at weights 17, 19 and 21. [The recurrence](../ordinary27_dual.cpp) reads those tables and the trace. [Expansion](../ordinary27_expand.py) supplies the reduction plan to [the moments program](../ordinary27_moments.cpp), checks weight 51 directly and reconstructs the ordered dictionary.
3. [Specialization](../ordinary27_hankel.py) constructs the lookup indices. [Rank elimination](../ordinary27_hankel.cpp) generates pivot pairs. The verifier's `create` reads the ordered dictionary and the finite pivot file. It compares every array with the corresponding case file and the other pivot file with the infinity array. The native rebuild checks the regenerated reference files too. The default check starts with the archived reference files.
4. [Generation of RHS solutions](../make_ordinary27_rhs.py) evaluates the seven selected columns and solves the 13 systems. [The seven-column check](../check_rhs_moments27.py) regenerates just those columns and compares weight 72 with the trace. The `--rebuild --rhs` path performs both steps and checks equality with the stored arrays without overwriting them. The old low-level generators expect the temporary files produced by earlier steps. They are not standalone release commands.

All files in this directory except this explanatory text are original computational data under the [MIT License](../../LICENSE). This text follows the [documentation license](../../README.md#license).
