# Mathematical proofs

[中文](README.md) · **[Browse the catalogue](CONTENTS.md)**

This is my collection of Lean 4 proofs, reductions, finite computations, and formalized counterexamples for public problems from Left to Solve and related sources. Each Lean file has a Chinese manuscript and an English manuscript, both available as a PDF and as editable LaTeX. The catalogue gives the conclusion of each paper, its source problem, and the exact submitted version.

| Section | Files | Scope |
| --- | ---: | --- |
| General results | 21 | Decimal digits for A131617, a counterexample to the cube-root bound for random bridges, and a three-factor gap for an arithmetic step of Kourovka 20.51. Additional results give an inward-walk moment bound, a criterion for extending graph self-minors, and radial measure comparisons for circumscribed polytopes. A lifting criterion for abelian kernels gives separate tests for the two SixTower relations. In A397519 every $2^L-2$ with $L\ge 1$ appears by an explicit index bound. Surjective markings in equal rank force word length at least $2(p-1)$. The radical bound for the weighted Pillai equation has sharp exponent $5/6$ when the gap varies. |
| Finite intervals | 3 | Two kernel proofs of 500,000 exponents each and a dual scan extending verification to one trillion. |
| Finite games | 2 | Optimal play in the Snake and the Hunter on the $7\times7$ grid ends at 38 edges. A fresh color can reverse a partially colored game position. |
| Conditional reductions | 18 | Branches of A083557, A160433, and A217157, and a reduction of the first 100 A389368 starts to twelve orbits. The Erdős 64 mixed-neighborhood step implies the bipartite case. Its two smallest orders force an eight-cycle. For Jordan regions, invisible-pair mass has a monotone limit, and rectangular corner notches have a unique optimal shape. A partial proof for A370394 handles two of its three residue classes. The fixed-advice inversion bound and the four-edge cut gluing argument each leave two hypotheses open. A branch of the Erdős discrepancy problem reduces to finite-image completely multiplicative functions and recurrent infinite orbits. The Erdős 86 reduction gives two ways to find denser faces of a cube. Finite truncations of Nikolov’s Conjecture A leave a uniform word-length bound open. The Rule 782 criterion, the carry estimate for Bogdanov’s recurrence and the entropy bound for powers of 3/2 each leave two open conditions. The entropy reduction gives layer tests for weighted Bernoulli sums. The convex polygon reduction proves an exact rank criterion on each signotope. |
| Formalizations of known results | 7 | Previously known results, five counterexamples, and a check of 66 weight-19 layouts for projective planes of order ten. |

### Decimal squares and four-block colorings

For all $A,B\ge 2$, the number $10^A+10^B+16$ is never a square. This excludes the suffix 16 for squares with digit sum nine. [English proof](preprints/en/DecimalSixteen.pdf) · [Original question](https://mathoverflow.net/questions/461569)

For four blocks, $\mathrm{Prop}(2,2,2,n)$ fails for every positive integer $n$ and $\mathrm{Prop}(3,3,3,3)$ holds. The infinite question is equivalent to a face selection problem with common block size bounds and remains open. [English proof](preprints/en/BlockDifferences.pdf) · [Independent checker](computations/BlockDifferences/check.py) · [Original question](https://mathoverflow.net/questions/293622)

### The Snake and the Hunter on the seven-by-seven grid

Opening at a corner, the snake can force 38 edges. From all 84 openings, the hunter can hold the length to 38. Lean and C++ programs independently replay both strategy certificates. [English proof](preprints/en/A394517Seven.pdf) · [Certificates and replay commands](computations/A394517) · [OEIS A394517](https://oeis.org/A394517)

The personal Left fork archives the 7 × 7 certificates. The official Left to Solve entry asks for the 6 × 6 value of 31. [Personal Left archive](https://github.com/mohui666/open-math-agents/tree/b5af328cbc4ae5a3d8365ac28c47c7aad99ba74a/research/oeis-a394517) · [Official 6 × 6 statement](https://lefttosolve.com/p/mo-244949) · [Official proposal on quadratic growth](https://github.com/lefttosolve2/open-math-agents/pull/220488)

### Bridges in a random subgraph

When each edge is retained with probability one half, the expected number of bridges separating two terminals can exceed every constant multiple of the cube root of the vertex count. The example iterates a graph with 108 vertices and 213 edges. Two independent exact programs count the base event, and Lean derives the counterexample from those counts. [English proof](preprints/en/BridgeCubeRoot.pdf) · [Original question](https://mathoverflow.net/questions/356093)

### Powers of three

For every integer $m\ge2$, the digit in position $m+3$ of $3^{10^m}$ is five, counting from zero at the units place. For a density-one set of positive multipliers $u$, there is an offset $j$ for which position $m+j$ of $3^{u10^m}$ is five for every sufficiently large $m$. An exact suffix formula also gives strings of fives at fixed negative offsets from a period multiple. [Negative offsets](preprints/en/A131617NegativeOffsets.pdf)

Every exponent $k>91$ with at most two nonzero decimal digits gives a power containing five. The same holds for a single digit term plus any offset from 0 to 91 whenever the resulting exponent exceeds 91. The unrestricted conjecture remains open. [Sparse exponents](preprints/en/A131617SparseExponents.pdf) · [Replay the finite checks](computations/A131617SparseExponents/verify.py)

Every exponent above 91 with at most five nonzero decimal digits gives a power containing five. The positions can be arbitrarily far apart. Two independent integer programs verify the bounded three-term cases. The separate four-term certificate checks 977,713,722 terminal cases. For every constant $L$, arbitrarily large $k$ also have powers with no five in the first $L$ plus the number of digits of $k$ places, counted from the right. [Three- and four-digit exponents](preprints/en/A131617ThreeDigits.pdf) · [Three-term replays](computations/A131617ThreeDigits) · [Four-term replay](computations/A131617FourDigits) · [Long suffixes](preprints/en/A131617DeepSuffix.pdf)

Among any $N$ consecutive nonnegative exponents, at most $C N^{0.938842}$ powers of three omit five, uniformly in the interval starting point. The proof counts two neighboring decimal blocks with a finite Fourier transform. [Uniform interval bound](preprints/en/A131617DecimalLift.pdf) · [Rational certificate](computations/A131617DecimalLift/fourier_bound.py)

Every exponent above 91 made up of at most three constant-digit runs gives a power containing five. At arbitrary run count, independently repeating each digit of any positive number at least 28 times also suffices. [Repeated-digit proof](preprints/en/A131617SignedExponents.pdf) · [Signed integer certificates](computations/A131617SignedExponents)

In any interval of $N$ exponents, the number of fives in a specified block of order $\log N\log\log N$ decimal places satisfies a central limit theorem. Any fixed set of distinct positions is asymptotically independent and uniform. [Deep-digit theorem](preprints/en/A131617DigitFrequency.pdf)

The exhaustive check extends from 50 billion to one trillion. Two implementations agree on every shard histogram, and Lean checks the 500 individual witnesses. [Interval verification](preprints/en/A131617IntervalCertificates.pdf) · [Programs and data](computations/A131617IntervalCertificates)

[English PDF](preprints/en/A131617MovingDigits.pdf) · [中文 PDF](preprints/zh/A131617MovingDigits.pdf) · [Lean proof](lean/Proofs/A131617MovingDigits.lean) · [OEIS A131617](https://oeis.org/A131617)

### Checking and building

Windows is the default platform for Lean checks. Run the following in PowerShell from the repository root with elan, Python 3 and curl installed. The project pins Lean and mathlib. Preparation checks each upstream statement and reduction against its SHA-256 digest.

```powershell
py -3 -X utf8 scripts/prepare.py
Push-Location lean
lake exe cache get
Pop-Location
py -3 -X utf8 scripts/check_proofs.py A394517Seven
py -3 -X utf8 computations/A394517/verify.py
```

On macOS or Linux, use the following to check the full collection.

```sh
python3 scripts/prepare.py
(cd lean && lake exe cache get)
python3 scripts/check_proofs.py
```

To check a single file, run `python3 scripts/check_proofs.py A131617MovingDigits`. The script audits the transitive axioms of the listed declarations in each module separately, including submissions that share the same theorem name. The upstream problem templates contain placeholders for open statements. The audit rejects results depending on `sorryAx` or axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

To typeset the papers with Tectonic and check the catalogue, run the commands below. Supply a module basename to the first command to build just its two editions.

```sh
python3 scripts/build_papers.py
python3 scripts/catalogue.py --check
```

### Sources and licenses

The manuscript, formalization, and catalogue layout follows the OpenAI mathematics repository. The Lean files preserve the submitted versions. The manuscripts were prepared with Codex assistance and credit prior arguments and counterexamples individually. [OpenAI mathematics](https://github.com/openai/math) · [Left to Solve](https://lefttosolve.com/)

The archived Lean code retains its Apache License 2.0. The manuscripts credit the source problems and prior solutions. Text taken from upstream sources retains its original license. [Lean code license](LICENSE) · [Attribution and license scope](NOTICE)

In any interval of $N$ exponents at most $O(N^{0.934526})$ powers of three omit five. Conditioning on about $1.4\log_{10}N$ low places omitting five preserves the limiting Benford distribution of the significand. In every interval of $N$ remainders, all but $O(N^{0.934526})$ admit every leading digit at every position. A second bound permits changes to one percent of the low exponent digits and arbitrary higher digits. [English proof](preprints/en/A131617LeadingTrailing.pdf)

Every leading position is covered when the remainder is at most five billion. Periodic blocks of value up to 99,999,999 admit arbitrary padding and repetition. Thirty low copies of a block other than all nines allow any higher prefix. [Proof and ranges](preprints/en/A131617PeriodicBlocks.pdf)
