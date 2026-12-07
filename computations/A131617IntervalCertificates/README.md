# Rightmost fives in consecutive powers of three

Every exponent from 50,000,000,001 through 1,000,000,000,000 gave a five. The [900-billion extension](100000000001-1000000000000.json) contains 450 consecutive shards of two billion exponents each. Its greatest zero-based position is 264, attained exactly once at exponent 168,359,171,324. In the earlier fifty-billion interval the largest zero-based position was 245, at exponent 94,173,046,165. The [report](50000000001-100000000000.json) contains the total position histogram and one record per billion-exponent shard. Each record has the inclusive endpoints, the first extremal exponent, and its zero-based position.

The base-$10^8$ program ran on macOS, and the independent base-$10^9$ program ran on Windows. Their complete per-shard histograms matched. The first program accepts an optional batch width from 1 to 16. Both verify the final residue at the next exponent. The comparison script also independently recomputes each recorded witness with Python's modular exponentiation.

Compile with C++17 and the GNU MP development library. Either executable can check an individual interval. To compare a short interval, including the deepest witness, run these commands from this directory.

```sh
g++ -std=c++17 -O3 scan8.cpp -lgmp -o scan8
g++ -std=c++17 -O3 scan9.cpp -lgmp -o scan9
python3 replay.py ./scan8 ./scan9 94173040000 94173139999 --chunk 25000 --jobs 2 --output smoke.json
```

For the first range, pass endpoints `50000000001 100000000000` and keep the default one-billion shard size. For the extension use endpoints `100000000001 1000000000000` and `--chunk 2000000000`. The [Lean file](../../lean/Proofs/A131617IntervalCertificates.lean) proves the correctness of its modular witness check and the exact rightmost five for all 500 listed witnesses.
