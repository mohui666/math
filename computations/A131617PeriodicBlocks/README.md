# Repeated blocks and arbitrary leading positions in A131617

For a positive exponent write its decimal expansion as one leading digit plus a remainder. Every possible position of that digit is covered when the remainder is at most 5,000,000,000. The periodic calculation covers block values from 1 to 99,999,999 at arbitrary padding widths and repetition counts. Thirty repetitions at the units end permit any higher prefix whenever the block is not entirely nines. The constant-run calculation covers at most four runs of arbitrary positive lengths. Each assertion concerns exponents above 91.

[Chinese proof](../../preprints/zh/A131617PeriodicBlocks.pdf) · [English proof](../../preprints/en/A131617PeriodicBlocks.pdf) · [Lean block and propagation identities](../../lean/Proofs/A131617PeriodicBlocks.lean)

Compile the programs with C++17, GMP headers, and the GMP library. Run a short check from this directory.

```sh
g++ -O3 -std=c++17 periodic.cpp -lgmp -o periodic
g++ -O3 -std=c++17 leading-remainders.cpp -lgmp -o leading-remainders
g++ -O3 -std=c++17 runs.cpp -lgmp -o runs
g++ -O3 -std=c++17 suffix_threshold.cpp -lgmp -o suffix_threshold
./periodic 1 99999
./leading-remainders 92 10000
python3 reference_rows.py 92 10000
```

The independent Python row check computes all 667,179 modular products for this sample. The 340-place C++ checker first tests a short affine block and obtains the same number of extension cases. Its second interval argument is inclusive. The periodic checker also uses inclusive endpoints. The run checker takes the number of runs, zero-based shard number, and total shard count.

The report archives each interval or run shard and the respective totals. Replay each part with the indicated executable. The four-run result was also checked unsharded on macOS. The Windows and macOS threshold checks agreed at every width through seven.

```sh
python3 replay.py periodic ./periodic --jobs 4
python3 replay.py rows ./leading-remainders --jobs 4
python3 replay.py runs ./runs --jobs 4
python3 replay.py thresholds ./suffix_threshold
```

The independent [base-one-million verifier](row-limbs.cpp) recomputes each candidate with an exact precomputed multiplier and compares its final base residue against modular exponentiation. It matched the extension total and the two maximum positions on all 100,000,000 remainders. Its [histogram and shard records](rows-92-100000000.json) locate every rightmost-five position in the finite extension tests. Compile it with the same C++17 and GMP flags and pass the inclusive endpoints.

The Windows extension for [remainders 100,000,001 through 1,000,000,000](rows-100000001-1000000000.json) has 35,384,819,814 finite cases. Its base and extension maximum positions are 222 and 301. All higher leading positions inherit the base witness. The total across both ranges is 39,808,531,170.

The [Windows range beyond one billion](rows-1000000001-3000000000.json) and [macOS range beyond three billion](rows-3000000001-5000000000.json) extend the cutoff to five billion remainders. Their case counts are 70,769,135,205 and 70,767,809,406. The combined number of checked finite extensions is 181,345,475,781.
