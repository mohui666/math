// Exact two-terminal reliability counts using GMP. With Homebrew's GMP, compile with
// c++ -O3 -std=c++17 -I/opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib bridge_certificate.cpp -lgmpxx -lgmp
// Where GMP is on the default include/library paths, omit -I and -L.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
struct Graph { int vertices; std::vector<Edge> edges; };
struct Components {
    std::vector<int> parent;
    explicit Components(int n) : parent(n) { std::iota(parent.begin(), parent.end(), 0); }
    int find(int u) { return parent[u] == u ? u : parent[u] = find(parent[u]); }
    void join(int u, int v) { parent[find(u)] = find(v); }
};
struct Counts { mpz_class number, signedSum; };
void require(bool value, const char* message) { if (!value) throw std::runtime_error(message); }

// Work with the quotient graph itself. Terminals are numbered 0 and 1.
Graph grid(int side, bool modified) {
    const int n = 2 + side * (side - 1);
    Components dsu(n);
    auto v = [side](int x, int y) {
        return x == 0 ? 0 : x == side ? 1 : 2 + (x - 1) * side + y;
    };
    if (modified) {
        require(side == 11, "the four contractions are specified for side 11");
        for (auto [x, y] : std::array<Edge, 4>{{{3,0},{5,0},{5,10},{7,10}}})
            dsu.join(v(x,y), v(x+1,y));
    }
    std::map<int,int> labels;
    auto label = [&](int u) { return labels.emplace(dsu.find(u), labels.size()).first->second; };
    label(0); label(1);
    Graph g{};
    for (int u = 2; u < n; ++u) label(u);
    g.vertices = labels.size();
    // Sweep from the right. At each column first process its vertical edges,
    // then process the leftward horizontal steps in the opposite row order.
    for (int x = side; x > 0; --x) {
        if (x < side)
            for (int y = side - 1; y > 0; --y)
                g.edges.emplace_back(label(v(x,y)), label(v(x,y-1)));
        for (int y = 0; y < side; ++y) {
            int h = x - 1;
            if (modified && ((h == 0 && (y == 3 || y == 5)) ||
                             (h == 10 && (y == 5 || y == 7)))) continue;
            int u = label(v(x,y)), w = label(v(h,y));
            if (u != w) g.edges.emplace_back(u,w); // the four contracted edges
        }
    }
    return g;
}

// Each nibble is the first position in its component among the active vertices.
// Counts store the number of prefixes and their total score 2*open - processed.
Counts transfer(const Graph &g) {
    using Key = std::uint64_t;
    using Table = std::unordered_map<Key, Counts>;
    std::vector<int> last(g.vertices, -1), active{0,1};
    for (int i = 0; i < static_cast<int>(g.edges.size()); ++i) {
        auto [u,w] = g.edges[i]; last[u] = last[w] = i;
    }
    Table states{{16, {1,0}}};
    Counts connected{};
    for (int i = 0; i < static_cast<int>(g.edges.size()); ++i) {
        const int oldSize = active.size();
        auto position = [&](int v) {
            auto it = std::find(active.begin(),active.end(),v);
            if (it != active.end()) return int(it-active.begin());
            active.push_back(v); return int(active.size()-1);
        };
        auto [u,w] = g.edges[i]; int a = position(u), b = position(w);
        require(active.size() <= 16, "frontier exceeds the key capacity");
        std::vector<int> keep, nextActive;
        for (int j = 0; j < static_cast<int>(active.size()); ++j) {
            int v = active[j];
            if (v < 2 || last[v] > i) { keep.push_back(j); nextActive.push_back(v); }
        }
        Table next; next.reserve(states.size());
        // Both extensions of a prefix that already connects the terminals succeed.
        connected.number *= 2; connected.signedSum *= 2;
        for (const auto &[key, totals] : states) {
            std::array<int,16> component{};
            for (int j = 0; j < static_cast<int>(active.size()); ++j)
                component[j] = j < oldSize ? int((key >> (4*j)) & 15) : j;
            for (bool open : {false,true}) {
                std::array<int,16> first; first.fill(-1);
                Key out = 0;
                for (int j = 0; j < static_cast<int>(keep.size()); ++j) {
                    int c = component[keep[j]];
                    if (open && c == component[b]) c = component[a];
                    if (first[c] < 0) first[c] = j;
                    out |= Key(first[c]) << (4*j);
                }
                auto &to = ((out >> 4) & 15) == 0 ? connected : next[out];
                to.number += totals.number; to.signedSum += totals.signedSum;
                if (open) to.signedSum += totals.number;
                else to.signedSum -= totals.number;
            }
        }
        active.swap(nextActive); states.swap(next);
    }
    return connected;
}

// A separate subset oracle rebuilds the graph from scratch at every mask.
Counts exhaustive(const Graph &g) {
    int m = g.edges.size(); require(m < 20, "exhaustive test only for small graphs");
    Counts out{};
    for (unsigned mask = 0; mask < (1u << m); ++mask) {
        Components partition(g.vertices); int open = 0;
        for (int i = 0; i < m; ++i) if ((mask >> i) & 1) {
            auto [u,v] = g.edges[i]; partition.join(u,v); ++open;
        }
        if (partition.find(0) == partition.find(1)) {
            ++out.number; out.signedSum += 2*open - m;
        }
    }
    return out;
}
int main() {
    for (int l : {2,3}) {
        auto g = grid(l,false); auto a = transfer(g), b = exhaustive(g);
        require(a.number == b.number && a.signedSum == b.signedSum, "small graph mismatch");
    }
    auto g = grid(11,true); int m = g.edges.size();
    require(g.vertices == 108 && m == 213, "wrong graph size");
    auto r = transfer(g); mpz_class all = mpz_class(1) << m;
    mpq_class slope(2*r.signedSum,all); slope.canonicalize();
    require(2*r.number == all && slope > mpq_class(239,40), "base inequality failed");
    mpq_class cube = slope*slope*slope;
    require(cube > m, "amplification inequality failed");
    std::cout << "vertices = " << g.vertices << "\nedges = " << m << "\nconnected = " << r.number
              << "\nsigned sum = " << r.signedSum << "\nslope = " << slope << '\n';
}
