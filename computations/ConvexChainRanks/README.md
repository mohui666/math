# Endpoint ranks for convex polygons

The Lean source [ConvexChainRanks](../../lean/Proofs/ConvexChainRanks.lean) proves a fixed-signotope equivalence and a conditional reduction. The Python scripts exercise the criterion independently. Neither the solver nor the Python implementation is trusted by the Lean proof.

## Reproduce on Windows

Run from the repository root after preparing the [pinned Lean environment](../../README.en.md). The scripts need Python 3 with assertions enabled. CaDiCaL 2.1.2 is on the pinned toolchain path. Allow about 1 GB of temporary space including the 16-ray trace.

```powershell
Set-Location lean
lake env py -3 -X utf8 ..\computations\ConvexChainRanks\run_fan.py
```

This checks 448 deterministic general-position integer samples against a separate exhaustive convex-hull search, constructs one-below-threshold witnesses and replays small UNSAT traces. The geometric samples range from 4 to 10 points. The explicit lower examples on 3, 7, 15, 31 and 63 points realize every proper width code. They use the classical Erdős–Szekeres construction. Within each two-block join all cross slopes exceed the slopes inside both blocks. The last singleton is omitted for the radial problem.

For a bounded search on the open 32-ray instance, add `--open-seconds 150`. The optional `--work <directory>` retains generated files. Use an empty folder for a new run. To emit only the open instance without the solver, run the following from the repository root.

```powershell
py -3 -X utf8 computations\ConvexChainRanks\fan_cnf.py 5 fan5.cnf
```

## Encoding

A sign variable is attached to each increasing triple. For each quadruple every three-term subsequence of its four signs must avoid both alternating patterns. This enforces at most one change. A path variable records a lower bound of at least two edges on a monochromatic path with a given first point and last edge. Single edges of either color are implicit. Matching turns seed two-edge paths and propagate each reached threshold to its successor. The upper bounds are k−1 for positive paths and k for negative paths. Span variables collect the reached thresholds by first and last point. A positive and negative pair with common ends and total length k+2 is forbidden, including larger pairs by downward closure. The single-edge bounds handle any pair with just one edge on one side.

The least reachable labels always satisfy the implications if the two geometric exclusions hold. Any satisfying assignment must contain those labels. Extra true reachability bits therefore cannot hide a forbidden pair. The Lean predicate has an explicit distinct-start pair, which follows from the counting argument at the threshold. It can be omitted from the solver input. No coordinate realizability constraint is present.

The proof checker `rup.py` replays positive LRAT hints. For each proposed clause it assumes all its literals false, follows the ordered unit clauses, and requires a conflict. It accepts only after deriving the empty clause. A missing hint, a non-unit step or an unsupported negative hint aborts the run. The small tests concern analogues below the assigned range.

## Observed Windows run

| Rays | Variables | Clauses | Checked additions | DIMACS SHA-256 |
|---:|---:|---:|---:|---|
| 4 | 11 | 21 | 3 | `7c0dd7ad5fc10d5a9252d70daafc6280c2b51731b38137f60edf289e0128d736` |
| 8 | 260 | 1,044 | 166 | `de6d9bdf5f6b8be2c0247eefba027b5fd572f1ac9badf7c68f6e32cf0113a1f4` |
| 16 | 3,424 | 26,888 | 1,185,752 | `5d5400c108a0742010708a1eee433b24af97d256fd3acd7fa9855d2c9034157b` |
| 32 | 38,634 | 563,649 | Inconclusive after 150 s | `9ce7dbba2e96bf10a734409fdd6c88156344dc428f62dbfaa86d8c3d69986c7c` |

Solver traces can vary with software builds. The stable comparison is the generated CNF hash and a successful replay to the empty clause. A satisfying assignment at 32 rays would require further study because signotopes may be nonrealizable. A timeout implies no mathematical conclusion.

The split-polygon counting argument follows [Baek and Balko](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). Compare [Dumitru's formulation of the 33-point problem](https://arxiv.org/abs/2512.24061) using four-point convexity.
