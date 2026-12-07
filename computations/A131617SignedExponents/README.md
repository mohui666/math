# Signed exponent digits

Let $d=1$ or $d=9$. Every $k>91$ such that $dk$ has a representation as at most four signed decimal terms at distinct positions has a decimal five in $3^k$. Coefficients range from $-9$ to $9$. In particular, every $k>91$ made up of at most three constant-digit runs is covered because multiplying by nine telescopes the three repunits. The positions and run lengths are unrestricted.

The [English](../../preprints/en/A131617SignedExponents.pdf) and [Chinese](../../preprints/zh/A131617SignedExponents.pdf) proofs give the negative carry, stable cutoff, digit inheritance and finite branching argument. The [Lean file](../../lean/Proofs/A131617SignedExponents.lean) also proves the separate result for any number of runs independently stretched to lengths of at least 28, including its finite digit checks.

Compile the verifier with a C++17 compiler and GNU MP.

```sh
g++ -std=c++17 -O3 verify.cpp -lgmp -o verify
./verify 4 0 1 1
./verify 4 0 1 9
```

The four arguments are the maximum number of terms, the zero-based shard index, the total shard count, and the divisor. For a six-way run, use indices 0 through 5 for each divisor. Shards partition the first finite term position. Every shard repeats the stable calculation. A missing witness aborts the run except at a terminal which the program verifies has numerator at most $91d$ or indivisible by $d$.

| Divisor | Offset classes | First omitted position in the finite search | Stable tests at depths 1 through 4 | Finite four-term terminals |
| ---: | ---: | ---: | --- | ---: |
| 1 | 30 | 250 | 576 / 111,024 / 17,950,860 / 86,815,152 | 11,424,649,122 |
| 9 | 30 | 219 | 576 / 106,848 / 17,275,752 / 55,447,308 | 6,258,254,346 |

The stable calculation uses 280 decimal places. Modular products use 620 places. The two divisor runs were completed on macOS and Windows respectively. The Lean module was built and its nine declarations audited on Windows with the repository toolchain.
