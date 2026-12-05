// Verify the global and local bare-edge inequalities on all labeled graphs through order seven.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Mask = unsigned;
using Neighborhoods = std::array<Mask, 7>;

int cardinality(Mask vertices) {
    return __builtin_popcount(vertices);
}

unsigned first(Mask vertices) {
    return static_cast<unsigned>(__builtin_ctz(vertices));
}

int main() {
    std::uint64_t graphs = 0, maximum_sets = 0;
    std::uint64_t global_equalities = 0, local_equalities = 0;
    for (int n = 0; n <= 7; ++n) {
        std::vector<std::pair<int, int>> pairs;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                pairs.emplace_back(i, j);
            }
        }
        std::uint64_t at_order = 0;
        for (Mask edges = 0; edges < (1u << pairs.size()); ++edges) {
            Neighborhoods adj{}, bare{};
            for (Mask rest = edges; rest; rest &= rest - 1) {
                auto [i, j] = pairs[first(rest)];
                adj[i] |= 1u << j;
                adj[j] |= 1u << i;
            }
            int bare_edges = 0;
            bool contains_four_clique = false;
            for (Mask rest = edges; rest && !contains_four_clique; rest &= rest - 1) {
                auto [i, j] = pairs[first(rest)];
                Mask common = adj[i] & adj[j];
                if (!common) {
                    bare[i] |= 1u << j;
                    bare[j] |= 1u << i;
                    ++bare_edges;
                }
                for (Mask bits = common; bits; bits &= bits - 1) {
                    if (adj[first(bits)] & common) {
                        contains_four_clique = true;
                        break;
                    }
                }
            }
            if (contains_four_clique) continue;

            std::array<bool, 128> independent{}, free{};
            independent[0] = free[0] = true;
            int alpha = 0, beta = 0;
            for (Mask set = 1; set < (1u << n); ++set) {
                unsigned added = first(set);
                Mask smaller = set & (set - 1);
                Mask neighbors = smaller & adj[added];
                independent[set] = independent[smaller] && !neighbors;
                free[set] = free[smaller] && !(smaller & bare[added]);
                for (Mask bits = neighbors; bits && free[set]; bits &= bits - 1) {
                    if (adj[first(bits)] & neighbors) free[set] = false;
                }
                if (independent[set]) alpha = std::max(alpha, cardinality(set));
                if (free[set]) beta = std::max(beta, cardinality(set));
            }
            int baseline = beta * (beta - alpha + 3);
            assert(2 * n <= bare_edges + baseline);
            global_equalities += (2 * n == bare_edges + baseline);

            for (Mask set = 0; set < (1u << n); ++set) {
                if (!independent[set] || cardinality(set) != alpha) continue;
                int clean = 0, contacts = 0;
                for (int x = 0; x < n; ++x) {
                    if ((set & (1u << x)) && !bare[x]) ++clean;
                    contacts += std::min(2, cardinality(bare[x] & set));
                }
                assert(2 * n + clean <= contacts + baseline);
                local_equalities += (2 * n + clean == contacts + baseline);
                ++maximum_sets;
            }
            ++at_order;
        }
        graphs += at_order;
        std::cout << n << " " << at_order << '\n';
    }
    assert(graphs == 1515256 && maximum_sets == 4297392);
    assert(global_equalities == 140 && local_equalities == 60024);
    std::cout << "maximum independent sets " << maximum_sets
              << ", local equalities " << local_equalities << '\n';
    std::cout << "labeled K4-free graphs " << graphs
              << ", global equalities " << global_equalities << '\n';
}
