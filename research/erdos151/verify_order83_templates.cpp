// Build with c++ -std=c++17 -O3. Pass the pinned TSV as the sole argument.
#define ERDOS151_FOUR_HOLES_LIBRARY
#include "verify_four_holes.cpp"
#include <sstream>

namespace order83 {

constexpr int n = 83;

Graph circulant(const std::vector<int>& distances, int degree) {
    require(distances.size() * 2 == static_cast<unsigned>(degree));
    require(std::is_sorted(distances.begin(),distances.end()));
    require(std::adjacent_find(distances.begin(),distances.end()) == distances.end());
    Graph graph(n);
    for (int d : distances) {
        require(d > 0 && 2*d < n);
        for (int i=0;i<n;++i) {
            add(graph[i],(i+d)%n);
            add(graph[i],(i+n-d)%n);
        }
    }
    for (int i=0;i<n;++i) {
        require(size(graph[i]) == degree && !contains(graph[i],i));
        members(graph[i],[&](int j) {
            require(contains(graph[j],i) && !size(intersection(graph[i],graph[j])));
        });
    }
    return graph;
}

class DominatingCover {
    Graph closed;
    Mask all{};

    bool search(Mask uncovered, Mask allowed, int remaining, std::vector<int>& chosen) {
        if (!size(uncovered)) return true;
        if (!remaining || size(uncovered) > remaining * size(closed[0])) return false;
        // Every valid completion selects one candidate covering the pivot.
        Mask branch{};
        int least=n+1;
        members(uncovered,[&](int x) {
            Mask options=intersection(allowed,closed[x]);
            int count=size(options);
            if (count < least) { least=count; branch=options; }
        });
        auto candidates=vertices(branch);
        std::vector<std::pair<int,int>> choices;
        for (int v : candidates) choices.emplace_back(size(intersection(uncovered,closed[v])),v);
        std::sort(choices.rbegin(),choices.rend());
        for (auto [gain,v] : choices) {
            if (size(uncovered) - gain > (remaining-1)*size(closed[0])) continue;
            allowed[v/64] &= ~(std::uint64_t{1} << (v%64));
            chosen.push_back(v);
            if (search(difference(uncovered,closed[v]),allowed,remaining-1,chosen)) return true;
            chosen.pop_back();
            // Subsequent branches exclude v, so they represent solutions whose
            // first candidate in this ordering is later.
        }
        return false;
    }

public:
    explicit DominatingCover(const Graph& graph) : closed(graph) {
        for(int i=0;i<n;++i) { add(all,i); add(closed[i],i); }
    }

    std::vector<int> minimum() {
        Mask allowed=all;
        allowed[0] &= ~std::uint64_t{1};
        for(int k=(n+size(closed[0])-1)/size(closed[0]);k<=n;++k) {
            // Rotate any minimum set to include 0.
            std::vector<int> chosen{0};
            if (!search(difference(all,closed[0]),allowed,k-1,chosen)) continue;
            Mask verify{};
            for(int x:chosen)verify=united(verify,closed[x]);
            require(size(verify)==n && static_cast<int>(chosen.size())==k);
            return chosen;
        }
        throw std::runtime_error("no dominating set");
    }
};

using Holes = std::array<int,4>;
Holes canonical(const Holes& h) {
    Holes best=h;
    for(int t:h) {
        Holes shifted;
        for(int i=0;i<4;++i) shifted[i]=(h[i]-t+n)%n;
        std::sort(shifted.begin(),shifted.end());
        best=std::min(best,shifted);
    }
    return best;
}

class IndependentSet {
    const Graph& graph;
    std::vector<int> best;
    void search(Mask active, std::vector<int>& chosen) {
        if (chosen.size()>best.size()) best=chosen;
        if (chosen.size()+size(active)<=best.size()) return;
        int vertex=-1, max_degree=-1;
        members(active,[&](int v){
            int d=size(intersection(active,graph[v]));
            if(d>max_degree){vertex=v; max_degree=d;}
        });
        if(vertex<0) return;
        active[vertex/64] &= ~(std::uint64_t{1}<<(vertex%64));
        chosen.push_back(vertex);
        search(difference(active,graph[vertex]),chosen);
        chosen.pop_back();
        search(active,chosen);
    }
public:
    explicit IndependentSet(const Graph& g): graph(g) {}
    std::vector<int> maximum(Mask active) {
        std::vector<int> chosen;
        search(active,chosen);
        Mask certificate{};
        for (int v:best) {
            require(contains(active,v) && !size(intersection(graph[v],certificate)));
            add(certificate,v);
        }
        return best;
    }
};

// Independent domination lower check. Enumerate combinations in increasing
// vertex order, with 0 fixed by rotation. A remaining center covers at most 17.
bool smaller_cover(const Graph& closed, Mask uncovered, int start, int left) {
    int u=size(uncovered);
    if(!u) return true;
    if(!left || u>17*left) return false;
    for(int x=start;x<=n-left;++x)
        if(smaller_cover(closed,difference(uncovered,closed[x]),x+1,left-1)) return true;
    return false;
}

void run(int id,int degree,const std::vector<int>& distances) {
    require(0<=id && id<5);
    static const std::array<std::uint64_t,5> expected_fours[] = {
        {1504126,1832640,1837454,1837620,1837620},
        {1504209,1829486,1837454,1837620,1837620},
        {1499810,1832889,1837454,1837620,1837620},
        {1503960,1819692,1836043,1837205,1837620},
        {1373318,1811641,1830399,1836873,1836873}
    };
    const int expected_dom[]={8,8,7,8,7};
    const std::uint64_t expected_cycles[]={78352,77107,77937,79182,74866};
    const int expected_alpha[]={12,12,13,12,13,12,12,12,12};
    int orbit_count=0;
    Graph graph=circulant(distances,degree);
    std::array<std::uint64_t,5> totals{};
    for(int a=1;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c) {
        Holes h{0,a,b,c};
        Decision valid=classify(graph,h);
        if (!valid.back() && h==canonical(h)) {
            Mask saturated{};
            for(int i=0;i<n;++i)add(saturated,i);
            for(int t:h){
                saturated=difference(saturated,graph[t]);
                saturated[t/64]&=~(std::uint64_t{1}<<(t%64));
            }
            auto indep=IndependentSet(graph).maximum(saturated);
            require(id==4 && orbit_count<9 && static_cast<int>(indep.size())==expected_alpha[orbit_count]);
            ++orbit_count;
            std::cout<<"residual "<<id<<" holes "<<a<<' '<<b<<' '<<c
                     <<" saturated "<<size(saturated)<<" alpha "<<indep.size()<<" independent";
            for(int v:indep)std::cout<<' '<<v;
            std::cout<<std::endl;
            int center=-1, best_budget=100;
            members(saturated,[&](int u) {
                int budget=0;
                for(int t:h) budget+=size(intersection(graph[u],graph[t]));
                if(budget<best_budget){ best_budget=budget; center=u; }
            });
            require(best_budget<13);
            std::cout<<"residual center "<<center<<" loss budget "<<best_budget<<std::endl;
        }
        for(unsigned i=0;i<totals.size();++i)totals[i]+=valid[i];
    }
    for(auto& x:totals) { require(n*x%4==0); x=n*x/4; }
    auto cycles=pentagons(graph);
    auto dom=DominatingCover(graph).minimum();
    require(totals==expected_fours[id] && cycles==expected_cycles[id]);
    require(static_cast<int>(dom.size())==expected_dom[id] && orbit_count==(id==4?9:0));
    Mask all{};
    Graph closed=graph;
    for(int v=0;v<n;++v) { add(all,v); add(closed[v],v); }
    require(!smaller_cover(closed,difference(all,closed[0]),1,expected_dom[id]-2));
    std::cout<<id<<" four";
    for(auto x:totals)std::cout<<' '<<x;
    std::cout<<" pentagons "<<cycles<<" domination "<<dom.size()<<" witness";
    for(int v:dom)std::cout<<' '<<v;
    std::cout<<std::endl;
}

} // namespace order83

#ifndef ERDOS151_ORDER83_LIBRARY
int main(int argc,char** argv) {
    require(argc==2);
    std::ifstream in(argv[1]);
    std::string line;
    require(bool(std::getline(in,line)) && line=="index\tdegree\tpositive_distances");
    int expected_id=0;
    while(std::getline(in,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream row(line);
        int id,degree,d;
        require(bool(row>>id>>degree) && id==expected_id++ && degree==16);
        std::vector<int> ds;
        while(row>>d)ds.push_back(d);
        require(row.eof());
        order83::run(id,degree,ds);
    }
    require(expected_id==5);
}
#endif
