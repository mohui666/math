// Independent experiments for BogdanovDyadicBlocks.lean.
// Build with c++ -std=c++17 -O2 check.cpp -o check && ./check.
// The first test is exhaustive. The second test samples 2-adic trajectories.
// Neither test is an assumption or a tactic used in the Lean file.

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>

using Word = std::uint64_t;

// Unsigned arithmetic is deliberately taken modulo 2^64.
static int order(Word x) {
    return x ? __builtin_ctzll(x) : 64;
}

static Word inverse(Word odd) {
    // odd^2 = 1 mod 8. Each iteration doubles the available precision.
    Word x = odd;
    for (int i = 0; i < 5; ++i) x *= 2 - odd*x;
    return x;
}

static bool checkTable() {
    int count = 0;
    for (int i : {5, 13})
        for (int a = 0; a < 16; a += 2)
            for (int d = 1; d < 16; d += 2)
                for (int c = 0; c < 16; ++c) {
                    if ((i*(i+1)*c - a*(i+a+d)*(i+1+d)) % 16) continue;
                    ++count;
                    if (c*(i+2+c+d) % 16) return false;
                }
    std::cout << "Admissible residue quadruples modulo 16 = " << count << '\n';
    return count == 256;
}

// The input at n-2^k+1 is 2^h*a with a odd. Track the value modulo 2^p.
// A change of x by z changes x*(j+x+d) by z*(2*x+j+d+z).
// Thus one multiplication guarantees p + min(p, v2(2*x+j+d)) bits.
// Cap at 64, then charge v2(j) bits when dividing. An odd denominator is
// invertible in the residue ring. No check of odd-part integrality is made.
static int gain(int k, Word d, Word m, int h, Word a) {
    Word x = a << h;
    int p = 64;
    const Word n = m << k;
    for (Word j = n - (Word(1) << k) + 1; j < n; ++j) {
        const int r = order(j);
        const Word numerator = (j+x+d)*x;
        if (p <= r) return -1;
        if (order(numerator) < r) return -2;
        p = std::min(64, p + std::min(p, order(2*x+j+d))) - r;
        x = (numerator >> r) * inverse(j >> r);
    }
    if (p <= k+h) return -1;
    if (order(x) < k+h) return -3;
    return order(x) == k+h ? 1 : 0;
}

int main() {
    if (!checkTable()) return 1;
    std::mt19937_64 rng(282159);
    int tested = 0, lowPrecision = 0, rightTies = 0;
    for (int k = 1; k <= 19; ++k) {
        const int cases = std::max(32, (1 << 18) >> k);
        for (int j = 0; j < cases; ++j) {
            Word d = rng() | 1;
            const Word m = 1 + rng()%1000;
            const Word a = rng() | 1;
            const int h = 1 + rng()%k;
            // Deliberately oversample the three exceptional bits.
            if (j%7 == 0) d |= Word(7) << (h-1);
            const int tie = gain(k, d, m, h, a);
            if (tie == -1) {
                ++lowPrecision;
                continue;
            }
            const bool special = k == h+3 && ((d >> (h-1)) & 7) == 7;
            if (tie < 0 || (h < k && tie && ((m%2 == 0) != special))) {
                std::cerr << "Failure at k=" << k << " h=" << h << " d=" << d
                          << " m=" << m << " a=" << a << " code=" << tie << '\n';
                return 1;
            }
            if (h < k && tie && m%2 == 0) ++rightTies;
            ++tested;
        }
    }
    std::cout << "Tested blocks = " << tested << "\nInsufficient precision = "
              << lowPrecision << "\nEven endpoint ties with h < k = " << rightTies << '\n';
    return lowPrecision == 0 && tested == 262304 && rightTies > 0 ? 0 : 1;
}
