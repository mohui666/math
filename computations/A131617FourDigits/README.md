# Four nonzero decimal digits in the exponent

Every exponent $k>91$ with at most four nonzero decimal digits gives a power $3^k$ containing a decimal five. The four decimal positions are unbounded. The program uses GNU MP exact integer arithmetic, checks all terminal cases of the finite search, and throws an error on any unverified branch.

Let $C_w=(3^{10^{w+2}}-1)/10^{w+3}$. With $j\ge w+2$ and $D=10^{j+1}$ the moving-block formula gives
$$
\lfloor 3^{r+u10^j}/D\rfloor\equiv\lfloor 3^r/D\rfloor+3^r u C_w\pmod{10^w}.
$$
For $v\le w$, the coefficients agree modulo $10^v$. These identities and inheritance through position $j$ for $j\ge2$ are proved in [the Lean development](../../lean/Proofs/A131617ThreeDigits.lean).

1. Use $w=240$. For $r=0$, test normalized multipliers $u$ with at most four terms and a nonzero units digit. For each $1\le r\le91$, allow at most three terms. When a partial product $3^r u C_w$ has a five at position $p$, every extension whose next position is greater than $p$ preserves it. Test precisely the remaining gaps and all nine coefficients. This yields a maximum rightmost position $p_r$ over the entire family for each $r$. The maxima for the four weights over the tested offsets are 64, 132, 198, and 188. In particular $p_0=188$.
2. For a partial exponent $r\le91$, the preceding argument covers any permitted continuation starting at position $j\ge\max(p_r+3,\operatorname{digits}(3^r))$. Apply the formula with width $p_r+1$, so the carry term vanishes. When $r>91$, each visited prefix has a five at some position $p$ in its 520-place residue. Every continuation starting at $j\ge\max(2,p)$ preserves it. At a small prefix with an existing five one can use the smaller of the two thresholds. Thus the remaining recursion is exhaustive with finite branching and depth at most four.
3. For a terminal position $j\ge2$ set $D=10^{j+1}$, $F=3^{10^j}=1+D b$, and $w'=\min(72,j+1,520-j-1)$. For the current value $y=3^r$, the first $w'$ places above $D$ of $yF^a$ equal $(\lfloor y/D\rfloor+a y b)\bmod10^{w'}$. If this short block has no five, test the full product modulo $10^{520}$. All truncated divisions retain at least the digits used by the test.

Summing four shards gave 1,719 one-term, 149,319 two-term, 12,102,705 three-term, and **977,713,722** four-term nodes in the bounded search. Of the four-term nodes, 972,044,048 passed the short-block check and 5,669,674 passed the full-residue check. The assertions particular to four digits are verified by the integer program. The Lean proof of the moving-block theorem and the bounded hypotheses for three digits are described separately in the [Chinese](../../preprints/zh/A131617ThreeDigits.pdf) and [English](../../preprints/en/A131617ThreeDigits.pdf) papers.

With a C++17 compiler, GMP development headers (including the standard C++ header) and the GMP library, the entire replay is:

```sh
g++ -std=c++17 -O3 verify.cpp -lgmp -o verify
./verify
```

The optional arguments are a zero-based shard number and a total shard count. All shards together partition the first nonzero position.

The direct mode computes the entire 520-place modular product at every terminal. Windows replayed all 977,713,722 terminals in this mode and agreed with the short-block run on every shard's node count.

```sh
./verify 0 1 --direct
```
