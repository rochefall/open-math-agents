// Compile with c++ -std=c++17 -O3. Pass either original red DIMACS template.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::array<std::uint64_t, 4>;
using Graph = std::vector<Mask>;
using Pair = std::pair<int, int>;
using Triple = std::array<int, 3>;
using Small = std::uint32_t;

void require(bool condition) {
    if (!condition) throw std::runtime_error("invalid template or failed certificate");
}

void add(Mask& mask, int vertex) {
    mask[vertex / 64] |= std::uint64_t{1} << (vertex % 64);
}
bool contains(const Mask& mask, int vertex) {
    return (mask[vertex / 64] >> (vertex % 64)) & 1;
}
int size(const Mask& mask) {
    int result = 0;
    for (auto word : mask) result += __builtin_popcountll(word);
    return result;
}
Mask intersection(Mask a, const Mask& b) {
    for (int i = 0; i < 4; ++i) a[i] &= b[i];
    return a;
}
Mask united(Mask a, const Mask& b) {
    for (int i = 0; i < 4; ++i) a[i] |= b[i];
    return a;
}
Mask difference(Mask a, const Mask& b) {
    for (int i = 0; i < 4; ++i) a[i] &= ~b[i];
    return a;
}
template<class Function> void members(const Mask& mask, Function visit) {
    for (int i = 0; i < 4; ++i) {
        auto word = mask[i];
        while (word) {
            visit(64*i + __builtin_ctzll(word));
            word &= word - 1;
        }
    }
}
std::vector<int> vertices(const Mask& mask) {
    std::vector<int> result;
    members(mask, [&](int x){ result.push_back(x); });
    return result;
}

Graph read_complement(const char* filename) {
    std::ifstream stream(filename);
    std::string tag, type;
    int n, edges;
    stream >> tag >> type >> n >> edges;
    require(tag == "p" && type == "edge" && (n == 180 || n == 193));
    Mask all{};
    for (int i = 0; i < n; ++i) add(all,i);
    Graph rows(n,all);
    for (int i = 0; i < n; ++i) rows[i][i/64] ^= std::uint64_t{1} << (i%64);
    int u,v,seen=0;
    while (stream >> tag >> u >> v) {
        require(tag == "e" && 1 <= u && u < v && v <= n);
        --u; --v;
        require(contains(rows[u],v));
        rows[u][v/64] ^= std::uint64_t{1} << (v%64);
        rows[v][u/64] ^= std::uint64_t{1} << (u%64);
        ++seen;
    }
    require(seen == edges);
    for (int i = 0; i < n; ++i) {
        require(size(rows[i]) == (n == 180 ? 27 : 28));
        for (int j = 0; j < n; ++j) {
            require(contains(rows[i],j) == contains(rows[0],(j-i+n)%n));
            if (contains(rows[i],j)) require(size(intersection(rows[i],rows[j])) == 0);
        }
    }
    return rows;
}

bool supported(const Graph& graph, const Mask& holes, int a, int b, int c) {
    auto witnesses = intersection(graph[a],intersection(graph[b],graph[c]));
    return size(difference(witnesses,holes)) > 0;
}

// Search vertex covers, retaining the common-neighbor condition on every
// triple in the partial cover. In the small version the cover size is <=2.
bool pinned_cover(const Graph& graph, const Mask& holes,
                  const std::vector<Pair>& conflicts, std::vector<int>& chosen,
                  bool small) {
    auto present = [&](int x) {
        return std::find(chosen.begin(),chosen.end(),x) != chosen.end();
    };
    for (auto [a,b] : conflicts) {
        if (present(a) || present(b)) continue;
        if (small && chosen.size() == 2) return false;
        for (int vertex : {a,b}) {
            bool valid = true;
            for (unsigned i=0;i<chosen.size();++i)
                for (unsigned j=0;j<i;++j)
                    if (!supported(graph,holes,vertex,chosen[i],chosen[j])) valid=false;
            if (!valid) continue;
            chosen.push_back(vertex);
            bool works = pinned_cover(graph,holes,conflicts,chosen,small);
            chosen.pop_back();
            if (works) return true;
        }
        return false;
    }
    return true;
}

// Can a graph with the permitted degrees contain a forbidden triangle for
// every candidate cover and partition? Each D3 vertex has at most three
// spare edges and each D4 vertex at most four.
// The search may allow extra host graphs, so only a negative result is used.
class TriangleChoices {
    std::vector<Triple> possible;
    std::vector<int> capacity;
    std::vector<Small> forbidden;
    std::vector<std::vector<int>> requirements;

    bool realized(const std::vector<Small>& graph, int index) const {
        auto [a,b,c] = possible[index];
        return (graph[a] >> b & 1) && (graph[a] >> c & 1) && (graph[b] >> c & 1);
    }
    bool can_block_all(const std::vector<Small>& graph) const {
        const std::vector<int>* unmet = nullptr;
        for (auto const& options : requirements) {
            bool hit = std::any_of(options.begin(),options.end(),
                                   [&](int t){ return realized(graph,t); });
            if (!hit && (!unmet || options.size() < unmet->size())) unmet = &options;
        }
        if (!unmet) return true;
        for (int index : *unmet) {
            auto [a,b,c] = possible[index];
            auto augmented = graph;
            augmented[a] |= (1u<<b)|(1u<<c);
            augmented[b] |= (1u<<a)|(1u<<c);
            augmented[c] |= (1u<<a)|(1u<<b);
            if (__builtin_popcount(augmented[a]) > capacity[a] ||
                __builtin_popcount(augmented[b]) > capacity[b] ||
                __builtin_popcount(augmented[c]) > capacity[c]) continue;
            bool impossible=false;
            for (auto [x,y] : std::array<Pair,3>{Pair{a,b},Pair{b,c},Pair{a,c}}) {
                Small common=augmented[x] & augmented[y];
                for(Small next=common;next;next&=next-1)
                    if (augmented[__builtin_ctz(next)] & common) impossible=true;
                for (Small rest=common;rest;rest&=rest-1) {
                    Small tri=(1u<<x)|(1u<<y)|(rest & -rest);
                    if (std::binary_search(forbidden.begin(),forbidden.end(),tri)) impossible=true;
                }
            }
            if (impossible) continue;
            if (can_block_all(augmented)) return true;
        }
        return false;
    }

public:
    bool guarantees_cover(const Graph& graph, const Mask& holes,
                          const std::vector<Pair>& conflicts, const std::vector<int>& top = {}) {
        std::vector<int> active=top;
        for (auto [a,b] : conflicts) { active.push_back(a); active.push_back(b); }
        std::sort(active.begin(),active.end());
        active.erase(std::unique(active.begin(),active.end()),active.end());
        int k = active.size();
        require(k <= 20);
        Small all_top=0;
        for(int i=0;i<k;++i) {
            bool high=std::find(top.begin(),top.end(),active[i])!=top.end();
            capacity.push_back(high?4:3);
            if(high) all_top |= 1u<<i;
        }
        std::vector<Small> edge_masks;
        for (auto [a,b] : conflicts) {
            int i = std::lower_bound(active.begin(),active.end(),a) - active.begin();
            int j = std::lower_bound(active.begin(),active.end(),b) - active.begin();
            edge_masks.push_back((1u<<i)|(1u<<j));
        }
        std::vector<Small> triangle_masks;
        for (int a=0;a<k;++a) for (int b=0;b<a;++b) for (int c=0;c<b;++c) {
            if (supported(graph,holes,active[a],active[b],active[c])) {
                forbidden.push_back((1u<<a)|(1u<<b)|(1u<<c));
                continue;
            }
            possible.push_back({a,b,c});
            triangle_masks.push_back((1u<<a)|(1u<<b)|(1u<<c));
        }
        std::sort(forbidden.begin(),forbidden.end());
        std::vector<Small> minimal;
        for (Small candidate=0;candidate<(1u<<k);++candidate) {
            if (candidate & all_top) continue;
            if (std::any_of(edge_masks.begin(),edge_masks.end(),
                            [&](Small e){ return !(candidate & e); })) continue;
            if (std::any_of(minimal.begin(),minimal.end(),
                            [&](Small p){ return (candidate & p) == p; })) continue;
            minimal.push_back(candidate);
            for(Small red=all_top;;red=(red-1)&all_top) {
                Small blue=all_top^red, red_group=red|candidate;
                if(__builtin_popcount(red)<=3 && __builtin_popcount(blue)<=3) {
                    std::vector<int> options;
                    for(unsigned j=0;j<triangle_masks.size();++j) {
                        Small tri=triangle_masks[j];
                        if((tri&red_group)==tri || (tri&blue)==tri) options.push_back(j);
                    }
                    if(options.empty()) return true;
                    requirements.push_back(options);
                }
                if(!red)break;
            }
        }
        return !can_block_all(std::vector<Small>(k));
    }
};

using Decision = std::array<bool,5>;
Decision classify(const Graph& graph, const std::array<int,4>& h) {
    Mask holes{}, high{}, boundary{};
    for (int x : h) { add(holes,x); boundary = united(boundary,graph[x]); }
    std::array<Mask,4> types;
    for (int i=0;i<4;++i) {
        types[i] = difference(intersection(graph[h[(i+1)%4]],
                   intersection(graph[h[(i+2)%4]],graph[h[(i+3)%4]])),holes);
        high = united(high,types[i]);
    }
    Mask four = intersection(types[0],graph[h[0]]);
    std::vector<Pair> conflicts;
    for (int i=0;i<4;++i) {
        auto group = vertices(difference(types[i],four));
        for (unsigned a=0;a<group.size();++a) for (unsigned b=0;b<a;++b)
            if (supported(graph,holes,h[i],group[a],group[b]))
                conflicts.emplace_back(group[a],group[b]);
    }
    bool boundary_ok = true;
    members(difference(boundary,holes),[&](int x) {
        if (size(intersection(graph[x],high)) > 1) boundary_ok = false;
    });
    require(boundary_ok == conflicts.empty());
    if (boundary_ok) return {true,true,true,true,true};

    auto top = vertices(four);
    bool forest = top.size() <= 2 ||
                  (top.size() == 3 && supported(graph,holes,top[0],top[1],top[2]));

    std::vector<int> chosen;
    bool small = forest && pinned_cover(graph,holes,conflicts,chosen,true);
    bool fixed = small || (forest && pinned_cover(graph,holes,conflicts,chosen,false));
    bool adaptive = fixed || (forest && TriangleChoices().guarantees_cover(graph,holes,conflicts));
    bool joint = adaptive || (top.size()<=6 && TriangleChoices().guarantees_cover(graph,holes,conflicts,top));
    return {false,small,fixed,adaptive,joint};
}

std::uint64_t pentagons(const Graph& graph) {
    int n=graph.size();
    std::vector<std::uint64_t> walks(n);
    walks[0]=1;
    for (int step=0;step<5;++step) {
        std::vector<std::uint64_t> next(n);
        for (int i=0;i<n;++i) members(graph[i],[&](int j){next[i]+=walks[j];});
        walks.swap(next);
    }
    std::uint64_t factorization=0;
    for (int i=0;i<n;++i) members(graph[i],[&](int j) {
        factorization += size(intersection(graph[0],graph[i])) *
                         size(intersection(graph[0],graph[j]));
    });
    require(factorization == walks[0] && n*walks[0]%10 == 0);
    return n*walks[0]/10;
}

#ifndef ERDOS151_FOUR_HOLES_LIBRARY
int main(int argc,char** argv) {
    require(argc==2);
    Graph graph=read_complement(argv[1]);
    int n=graph.size();
    std::array<std::uint64_t,5> totals{};
    for (int a=1;a<n;++a) for (int b=a+1;b<n;++b) for (int c=b+1;c<n;++c) {
        Decision admitted=classify(graph,{0,a,b,c});
        for (unsigned i=0;i<totals.size();++i) totals[i]+=admitted[i];
    }
    for (auto& count : totals) {
        require(n*count%4 == 0);
        count=n*count/4;
    }
    using Expected=std::array<std::uint64_t,5>;
    require(totals == (n==180 ? Expected{31298265,41549445,42206805,42287805,42288885}
                              : Expected{40618201,54218718,55808073,55946454,55953788}));
    auto cycles=pentagons(graph);
    require(cycles == (n==180 ? 1191060u : 1395969u));
    std::cout << n << " four-set counts (boundary, two pins, supported pins, adaptive pins, joint pins)";
    for (auto count : totals) std::cout << ' ' << count;
    std::cout << "; five-cycle count " << cycles << '\n';
}
#endif
