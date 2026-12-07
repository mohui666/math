# Exponents with at most five nonzero digits

For every exponent k above 91 with at most five nonzero decimal digits, its power of three contains a decimal five. The five positions can be arbitrarily far apart. [English proof](../../preprints/en/A131617ThreeDigits.pdf) · [中文证明](../../preprints/zh/A131617ThreeDigits.pdf) · [Lean moving-block identity](../../lean/Proofs/A131617ThreeDigits.lean)

The [report](report.json) contains all 92 small-remainder cutoffs, maximum normalized witness positions, normalized node counts and 280 ordinary branch counts. Each row starts with the lowest nonzero position, followed by the counts at weights one through five. The last counts sum to 116,259,706,692. The two independent normalization implementations agreed at every remainder. The finite search ran at 720 places on Windows and macOS.

Compile with a C++17 compiler and GNU MP. Run the following commands in this directory.

```sh
g++ -O3 -std=c++17 normalized-five.cpp -lgmp -o normalized-five
g++ -O3 -std=c++17 sparse-limbs.cpp -lgmp -o sparse-limbs
g++ -O3 -std=c++17 reference-bounds.cpp -lgmp -o reference-bounds
./normalized-five > normalization.txt
tail -1 normalization.txt | xargs > calculated.txt
xargs < cutoffs.txt | cmp - calculated.txt
./sparse-limbs 5 0 280 cutoffs.txt
```

The middle arguments of the last command are the inclusive beginning and exclusive end of a range of first positions. Ranges can be partitioned across processors. The slower direct normalization can be checked with `./reference-bounds --bounds | tail -1 | xargs | cmp - calculated.txt`. For a small cross-check, `./sparse-limbs 4 5 6 cutoffs.txt` gives the same four node counts as the independent four-position GMP program on its shard 5 of 400.
