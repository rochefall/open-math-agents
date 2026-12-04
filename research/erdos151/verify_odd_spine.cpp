// Independent finite check for the two odd cycles in Theorem 2.
// Compile with c++ -std=c++17 -O2 verify_odd_spine.cpp -o verify_odd_spine.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Order = std::array<int, 5>;
using WordSet = std::uint32_t;

static int bit(int word, int i) { return (word >> i) & 1; }
static bool split(int x, int y, int z) { return x != y || y != z; }

// Enumerate the internal spoke(s) on literal two- and three-edge paths.
// This computation takes its inputs from the graph triangle constraints.
static bool segment(bool odd, int start, int a, int b) {
    for (int x = 0; x < 2; ++x) {
        if (!split(a, x, start)) continue;
        if (!odd && split(x, b, 1-start)) return true;
        if (odd) {
            for (int y = 0; y < 2; ++y)
                if (split(x, y, 1-start) && split(y, b, start)) return true;
        }
    }
    return false;
}

static std::array<WordSet, 32> possibilities(const Order& order, int parity) {
    std::array<WordSet, 32> out{};
    for (int labels = 0; labels < 32; ++labels) {
        for (int word = 0; word < 32; ++word) {
            bool ok = true;
            for (int i = 0; i < 5 && ok; ++i)
                ok = segment(bit(parity,i), bit(labels,i), bit(word,order[i]),
                             bit(word,order[(i+1)%5]));
            if (ok) out[labels] |= WordSet{1} << word;
        }
    }
    return out;
}

static WordSet allowed_partners(WordSet left) {
    WordSet right = 0;
    for (int a = 0; a < 32; ++a) {
        if (!(left & (WordSet{1} << a))) continue;
        for (int b = 0; b < 32; ++b)
            if ((a & b) == 0 || (a | b) == 31) right |= WordSet{1} << b;
    }
    return right;
}

// A slot is 2*segment + position from its initial marked vertex.
static bool all_equal(int labels, int x, int y, int z) {
    auto value = [labels](int slot) { return bit(labels,slot/2) ^ (slot%2); };
    return value(x) == value(y) && value(y) == value(z);
}

static bool single_row(const std::vector<std::array<int,2>>& bad, int side, int parity) {
    for (int x = 0; x < 10; ++x) for (int y = x+1; y < 10; ++y)
        for (int z = y+1; z < 10; ++z) {
            if (x/2 == y/2 || y/2 == z/2) continue;
            if (parity != 31 && ((x|y|z)&1)) continue;
            if (std::all_of(bad.begin(),bad.end(),[&](const auto& b) {
                return all_equal(b[side],x,y,z);
            })) return true;
        }
    return false;
}

int main() {
    const Order standard{0,1,2,3,4}, exceptional{0,2,4,1,3};
    std::map<int, int> frequency;
    std::uint64_t tested = 0;
    auto order = standard;
    do {
        if (order[1] > order[4]) continue;
        for (int p = 1; p < 32; ++p) {
            if (!__builtin_parity(p)) continue;
            auto left = possibilities(standard,p);
            for (auto& entry : left) entry = allowed_partners(entry);
            for (int q = 1; q < 32; ++q) {
                if (!__builtin_parity(q)) continue;
                const auto right = possibilities(order,q);
                std::vector<std::array<int,2>> bad;
                for (int a = 0; a < 32; ++a) for (int b = 0; b < 32; ++b) {
                    ++tested;
                    if (!(left[a] & right[b])) bad.push_back({a,b});
                }
                ++frequency[static_cast<int>(bad.size())];
                if (bad.empty()) continue;
                if (bad.size() == 20) {
                    assert(p == 31 && q == 31 && order == exceptional);
                    for (auto [a,b] : bad)
                        assert(all_equal(a,0,2,5) || all_equal(a,4,7,9) ||
                               all_equal(b,0,2,7) || all_equal(b,1,6,9));
                } else {
                    assert(bad.size() == 2 || (bad.size() == 4 && p == 31 && q == 31));
                    assert(single_row(bad,0,p) || single_row(bad,1,q));
                }
            }
        }
    } while (std::next_permutation(order.begin()+1,order.end()));
    assert((frequency == std::map<int,int>{{0,2901},{2,165},{4,5},{20,1}}));
    assert(tested == 3145728);
    std::cout << tested << " assignments checked; shape counts";
    for (const auto& [n,count] : frequency) std::cout << " [" << n << "]=" << count;
    std::cout << '\n';
}
