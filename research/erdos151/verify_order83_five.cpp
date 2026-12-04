// Compiler: C++17. Run with desk83.tsv as the argument.
// Requires verify_order83_templates.cpp and verify_four_holes.cpp alongside.
#define ERDOS151_ORDER83_LIBRARY
#include "verify_order83_templates.cpp"

namespace five_holes {
using namespace order83;
using Five = std::array<int,5>;
using Row = std::array<int,n>;
// On at most 20 exterior vertices splitting reduces the required sizes
// to the classical R(3,k), k=1,...,6.
constexpr std::array<int,7> exterior_threshold{0,1,3,6,9,14,18};

int budget_with_root(const Graph& graph, int root, const Row& loss, int best) {
    // The template neighbors of this surviving root all lie in a free host set.
    // Holes have loss 99 and are skipped.
    std::array<int,6> count{};
    int total=0, neighbors=0;
    members(graph[root],[&](int y){
        if(loss[y]<6) { ++count[loss[y]]; total+=loss[y]; ++neighbors; }
    });
    int largest=5;
    for(int k=17-neighbors;k<=6;++k) {
        best=std::min(best,total+exterior_threshold[k]);
        while(largest && !count[largest]) --largest;
        --count[largest]; total-=largest;
        if(best<=14) break;
    }
    return best;
}

bool saturated_vertex_extension(const Graph& graph, const Row& loss) {
    // Find z with all 16 neighbors present, a surviving root u, and 14
    // neighbors of u distinct from and anticomplete to z, of total loss ≤11.
    for(int z=0;z<n;++z) if(loss[z]==0) {
        for(int u=0;u<n;++u) if(loss[u]<6) {
            std::vector<int> costs;
            members(graph[u],[&](int v){
                if (v!=z && loss[v]<6 && !contains(graph[z],v)) costs.push_back(loss[v]);
            });
            if(costs.size()<14) continue;
            std::sort(costs.begin(),costs.end());
            int sum=0;
            for(int j=0;j<14;++j) sum+=costs[j];
            if(sum<=11) return true;
        }
    }
    return false;
}

void verify(const Graph& graph,int index) {
    std::array<Row,n> common{};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        common[i][j]=size(intersection(graph[i],graph[j]));
    int one_root=0, extra_vertex=0;
    for(int a=1;a<n;++a) for(int b=a+1;b<n;++b) for(int c=b+1;c<n;++c) {
        Five holes{0,a,b,c,0};
        Row cost4{}, loss4{};
        for(int i=0;i<n;++i)for(int j=0;j<4;++j){
            cost4[i]+=common[i][holes[j]];
            loss4[i]+=contains(graph[i],holes[j]);
        }
        for(int e=c+1;e<n;++e){
            holes[4]=e; int best=n;
            // A zero-loss root has all 16 template neighbors. Their total
            // loss is the sum of its common-neighbor counts with the holes.
            for(int i=1;i<n;++i)
                if(i!=a && i!=b && i!=c && i!=e && !loss4[i] && !contains(graph[i],e))
                    best=std::min(best,1+cost4[i]+common[i][e]);
            if(best<=14){ ++one_root; continue; }
            Row loss{};
            for(int i=0;i<n;++i)loss[i]=loss4[i]+contains(graph[i],e);
            for(int h:holes)loss[h]=99;
            for(int u=1;u<n && best>14;++u) {
                if(loss[u]>5)continue;
                if(exterior_threshold[1+loss[u]]>=best)continue;
                best=budget_with_root(graph,u,loss,best);
            }
            if(best<=14){ ++one_root; continue; }
            require(index==1 && best==15 && saturated_vertex_extension(graph,loss));
            ++extra_vertex;
        }
    }
    require(one_root+extra_vertex==1749060 && extra_vertex==(index==1?10:0));
    require(n*one_root%5==0 && n*extra_vertex%5==0);
    std::cout<<index<<" five-sets, one-root "<<n*one_root/5
             <<", one additional saturated vertex "<<n*extra_vertex/5<<'\n';
}
} // namespace five_holes

int main(int argc,char** argv){
    require(argc==2);
    std::ifstream input(argv[1]);
    std::string line;
    require(bool(std::getline(input,line)) && line=="index\tdegree\tpositive_distances");
    int index=0;
    while(std::getline(input,line)){
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream row(line);
        int id,degree,d;
        require(bool(row>>id>>degree) && id==index++ && degree==16);
        std::vector<int> distances;
        while(row>>d)distances.push_back(d);
        require(row.eof());
        five_holes::verify(order83::circulant(distances,degree), id);
    }
    require(index==5);
}
