// A second count: sweep 11 row ends from left to right. This checks the uncontracted
// strip with eight prescribed edge states. Compile with the same GMP flags as bridge_certificate.cpp.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
using Key = std::uint64_t;
constexpr int rows = 11;
struct Moments { mpz_class ways, openSum; };
using Table = std::unordered_map<Key,Moments>;

// Label zero marks the source component; a nonzero label is one plus the first
// slot of a block. In a horizontal step the open branch is the identity; the
// closed branch replaces the slot by a singleton. In a vertical step the closed
// branch is the identity, and the open branch joins slots y-1 and y.
bool change(Key key, int y, bool horizontal, Key &out) {
    auto label = [key](int j) { return int((key >> (4*j)) & 15); };
    int from = label(y), to = horizontal ? 15 : label(y-1);
    if (!horizontal && from == 0) { from = to; to = 0; }
    std::array<int,16> canonical{};
    bool source = false; out = 0;
    for (int j = 0; j < rows; ++j) {
        int c = label(j);
        if (horizontal && y == j) c = 15;
        else if (!horizontal && c == from) c = to;
        if (c == 0) source = true;
        else {
            if (canonical[c] == 0) canonical[c] = j+1;
            out |= Key(canonical[c]) << (4*j);
        }
    }
    return source; // Once lost, no future edge can reach the source.
}
void step(Table &states, int y, bool horizontal, int fixed) {
    Table next; next.reserve(states.size());
    for (const auto &[key,m] : states) {
        for (int b = 0; b < 2; ++b) {
            if (fixed >= 0 && b != fixed) continue;
            Key out = key;
            if ((horizontal ? b==0 : b==1) && !change(key,y,horizontal,out)) continue;
            auto &z = next[out]; z.ways += m.ways; z.openSum += m.openSum;
            if (fixed < 0 && b == 1) z.openSum += m.ways;
        }
    }
    states.swap(next);
}
int main() {
    Table states{{0,{1,0}}}; int m = 0;
    for (int x = 0; x < rows; ++x) for (int y = 0; y < rows; ++y) {
        int fixed = -1;
        if ((x==0 && (y==3 || y==5)) || (x==10 && (y==5 || y==7))) fixed = 0;
        if ((y==0 && (x==3 || x==5)) || (y==10 && (x==5 || x==7))) fixed = 1;
        step(states,y,true,fixed); m += fixed < 0;
        if (x+1 < rows && y > 0) { step(states,y,false,-1); ++m; }
    }
    Moments total{};
    // All right-boundary slots are wired to one terminal. Every surviving state connects it.
    for (const auto &[key,m] : states) { total.ways += m.ways; total.openSum += m.openSum; }
    mpz_class all = mpz_class(1) << m;
    mpq_class c(4*total.openSum - 2*m*total.ways,all); c.canonicalize();
    if (m!=213 || 2*total.ways != all || c <= mpq_class(239,40))
        throw std::runtime_error("strip certificate failed");
    std::cout << "edges = " << m << "\nconnected = " << total.ways << "\nopen sum = "
              << total.openSum << "\nslope = " << c << '\n';
}
