// Checks an additional free-set certificate at the remaining four-hole patterns.
#define ERDOS151_FOUR_HOLES_LIBRARY
#include "verify_four_holes.cpp"

int exterior_needed(const Graph& graph, const std::vector<std::vector<int>>& common,
                    const std::array<int,4>& holes) {
    const std::array<int,5> required{1,3,6,9,14};
    std::array<int,4> hole_degrees{};
    for (int i=0;i<4;++i)
        for (int j : holes) hole_degrees[i] += contains(graph[holes[i]],j);
    int best=static_cast<int>(graph.size())+1;
    for (int u=0;u<static_cast<int>(graph.size());++u) {
        if (std::find(holes.begin(),holes.end(),u)!=holes.end()) continue;
        int loss=0, budget=0;
        for (int i=0;i<4;++i) {
            const int t=holes[i];
            budget += common[u][t];
            if (contains(graph[u],t)) {
                ++loss;
                budget -= hole_degrees[i];
            }
        }
        // Recount the same boundary allowance from the surviving neighbors.
        int direct=0;
        std::array<int,5> histogram{};
        members(graph[u],[&](int a) {
            if (std::find(holes.begin(),holes.end(),a)==holes.end()) {
                int lost=0;
                for (int h : holes) lost+=contains(graph[a],h);
                direct+=lost;
                ++histogram[lost];
            }
        });
        require(budget==direct);
        best=std::min(best,budget+required[loss]);
        // Dropping an expensive old neighbor can leave more exterior
        // vertices available to supply the extra free vertices.
        int dropped=0;
        for (int cost=4;cost>=1;--cost) {
            for (int i=0;i<histogram[cost] && loss+dropped<4;++i) {
                budget-=cost;
                ++dropped;
                best=std::min(best,budget+required[loss+dropped]);
            }
        }
    }
    return best;
}

int main(int argc,char** argv) {
    require(argc==2);
    const Graph graph=read_complement(argv[1]);
    const int n=static_cast<int>(graph.size());
    const int max_outside=n==180 ? 17 : 9;
    std::vector<std::vector<int>> common(n,std::vector<int>(n));
    for (int i=0;i<n;++i) for (int j=0;j<n;++j)
        common[i][j]=size(intersection(graph[i],graph[j]));
    std::vector<std::uint64_t> counts(max_outside+1);
    std::uint64_t baseline=0, all=0;
    for (int a=1;a<n;++a) for (int b=a+1;b<n;++b) for (int c=b+1;c<n;++c) {
        ++all;
        const std::array<int,4> holes{0,a,b,c};
        if (classify(graph,holes).back()) {
            ++baseline;
            continue;
        }
        const int needed=exterior_needed(graph,common,holes);
        for (int q=needed;q<=max_outside;++q) ++counts[q];
    }
    const std::vector<std::uint64_t> expected = n==180
        ? std::vector<std::uint64_t>{42288885,42288885,42291045,42294465,42296445,
                                     42296805,42296805,42296805,42296805,42296805,
                                     42296805,42296805,42296805}
        : std::vector<std::uint64_t>{55953788,55954174,55963052,56004933,56029251};
    for (int q=5;q<=max_outside;++q) {
        require(n*(baseline+counts[q])%4==0);
        require(n*(baseline+counts[q])/4==expected.at(q-5));
        std::cout<<"template "<<n<<", host "<<n-4+q<<": "
                 <<n*(baseline+counts[q])/4<<" / "<<n*all/4<<'\n';
    }
}
