// Check the maximum possible number of forced vertices in a one-vertex
// extension with bounded degree, over an input catalogue in graph6 format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Counts = std::array<std::uint64_t, 40>;

int size_of(Mask m) { return __builtin_popcountll(m); }
int first(Mask m) { return __builtin_ctzll(m); }
Mask unit(int v) { return Mask(1) << v; }

struct Graph {
    int n;
    Mask all;
    std::array<Mask, 40> adj{};
    explicit Graph(const std::string& line) {
        n = int(line.at(0)) - 63;
        if (n < 1 || n >= 40 || line.size() != 1 + (n*(n-1)/2+5)/6)
            throw std::runtime_error("invalid graph6 header");
        all = unit(n)-1;
        int k = 0;
        for (int j=1; j<n; ++j) for (int i=0; i<j; ++i,++k) {
            int symbol = int(line.at(1+k/6))-63;
            if (symbol<0 || symbol>63) throw std::runtime_error("invalid graph6 digit");
            if ((symbol >> (5-k%6)) & 1) { adj[i] |= unit(j); adj[j] |= unit(i); }
        }
        for (int v=0; v<n; ++v) for (Mask ns=adj[v]; ns; ns &= ns-1)
            if (adj[v] & adj[first(ns)]) throw std::runtime_error("input triangle");
    }
};

struct Extension {
    const Graph& g;
    int target, cap;
    std::vector<Mask> sets;
    std::vector<Mask> neighborhoods;
    int largest = 0;
    Mask example_a=0, example_core=0;
    std::uint64_t number = 0;
    Extension(const Graph& graph, int t, int allowed):g(graph),target(t),cap(allowed) {}

    void independent(Mask candidates, Mask picked, int needed) {
        if (needed==0) {
            if (candidates) throw std::runtime_error("independence number too large");
            sets.push_back(picked);
            return;
        }
        while (size_of(candidates)>=needed) {
            int v=first(candidates);
            candidates &= candidates-1;
            independent(candidates & ~g.adj[v],picked|unit(v),needed-1);
        }
    }
    void inspect(Mask a) {
        ++number;
        Mask common=g.all;
        // Full-degree neighborhoods are inexpensive maximum independent sets.
        for (Mask i:neighborhoods) if (!(i&a)) {
            common &= i;
            if (!common) { largest=std::max(largest,1); return; }
        }
        // The catalogue supplies the Ramsey upper bound at the next order.
        // Independently check the needed disjoint witness for each maximal A.
        for (Mask i:sets) if (!(i&a)) {
            common &= i;
            if (!common) break;
        }
        if (common==g.all) throw std::runtime_error("extension retains old independence number");
        if (1+size_of(common)>largest) {
            largest=1+size_of(common); example_a=a; example_core=common;
        }
    }
    void capped(Mask a, Mask next) {
        if (size_of(a)<=cap) { inspect(a); return; }
        // A largest permitted subset of a maximal independent neighborhood has
        // exactly cap members. Delete in increasing order to generate subsets.
        while (size_of(next)>=size_of(a)-cap) {
            Mask v=next & -next;
            next-=v;
            capped(a^v,next);
        }
    }
    void maximal(Mask p, Mask x, Mask a) {
        if (!p) { if (!x) capped(a,a); return; }
        // Bron--Kerbosch in the complement of the deficient-vertex subgraph.
        int pivot=first(p|x);
        Mask visit=p & (g.adj[pivot]|unit(pivot));
        while (visit) {
            int v=first(visit);
            visit &= visit-1;
            Mask inside=g.all & ~(g.adj[v]|unit(v));
            maximal(p&inside,x&inside,a|unit(v));
            p &= ~unit(v);
            x |= unit(v);
        }
    }
    void run() {
        independent(g.all,0,target);
        if (sets.empty()) throw std::runtime_error("independence number too small");
        Mask deficient=0;
        for (int v=0;v<g.n;++v) {
            int d=size_of(g.adj[v]);
            if (d<target) deficient |= unit(v);
            else if (d==target) neighborhoods.push_back(g.adj[v]);
            else throw std::runtime_error("degree exceeds prescribed independence");
        }
        maximal(deficient,0,0);
    }
};

int main(int argc,char** argv) {
    if(argc!=2 && argc!=3) return 2;
    int target=std::stoi(argv[1]);
    int cap=argc==3?std::stoi(argv[2]):target;
    if (cap<0 || cap>target) return 2;
    Counts histogram{}; std::uint64_t count=0, extensions=0;
    std::string line;
    while (std::getline(std::cin,line)) {
        if(!line.empty() && line.back()=='\r') line.pop_back();
        if(line.empty()) continue;
        Graph graph(line); Extension check(graph,target,cap); check.run();
        if (check.largest>=2 && !histogram.at(check.largest)) {
            std::cout<<"Example: graph6="<<line<<" neighbor-mask="<<check.example_a
                     <<" common-old-mask="<<check.example_core<<"\n";
        }
        ++histogram.at(check.largest); ++count; extensions+=check.number;
    }
    std::cout<<"m="<<target<<" new-degree-cap="<<cap<<" graphs="<<count<<" neighborhood-tests="<<extensions;
    for(int i=0;i<40;++i) if(histogram[i]) std::cout<<" max-core-"<<i<<"="<<histogram[i];
    std::cout<<"\n";
}
