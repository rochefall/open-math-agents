// Check deletions supported on the union of two arbitrary cyclic progressions.
// Compile with c++ -std=c++17 -O3 and pass the original DIMACS .clq file.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = std::array<std::uint64_t,4>;

void require(bool condition) {
    if (!condition) throw std::runtime_error("invalid input or failed certificate");
}
void put(Mask& s, int i) { s[i/64] |= std::uint64_t{1} << (i%64); }

struct Segment {
    Mask vertices{}, covered{};
};
bool covers(const Mask& a, const Mask& b, const Mask& all) {
    for (int i=0;i<4;++i) if ((a[i]|b[i]) != all[i]) return false;
    return true;
}
int union_size(const Mask& a,const Mask& b) {
    int r=0;
    for(int i=0;i<4;++i) r+=__builtin_popcountll(a[i]|b[i]);
    return r;
}
int main(int argc,char** argv) {
    require(argc==2);
    std::ifstream in(argv[1]);
    std::string p,type,tag;
    int n,edge_count,u,v;
    in>>p>>type>>n>>edge_count;
    require(p=="p" && type=="edge" && (n==193 || n==209));
    std::vector<std::vector<bool>> adj(n,std::vector<bool>(n,true));
    for(int i=0;i<n;++i) adj[i][i]=false;
    int read=0;
    while(in>>tag>>u>>v) {
        require(tag=="e" && 1<=u && u<v && v<=n && adj[u-1][v-1]);
        adj[u-1][v-1]=adj[v-1][u-1]=false;
        ++read;
    }
    require(read==edge_count);
    const int alpha=(n==193?28:30), k=(n==193?12:10);
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) {
        require(adj[i][j]==adj[0][(j-i+n)%n]);
        if(adj[i][j]) for(int t=0;t<n;++t) require(!adj[i][t] || !adj[j][t]);
    }
    std::vector<std::vector<int>> patterns;
    if(n==193) {
        patterns={
            {0,3,15,27,30,31,43,46,48,50,55,73,74,76,78,90,92,94,95,113,118,120,122,125,138,141,153,165},
            {0,1,16,19,28,41,43,44,46,59,61,63,68,86,87,89,91,105,107,108,126,131,133,135,149,151,154,166}};
    } else {
        patterns.emplace_back();
        for(int i=0;i<n;++i) if(adj[0][i])patterns.back().push_back(i);
    }
    std::vector<std::vector<Mask>> hits;
    for (auto const& independent:patterns) {
        require(int(independent.size())==alpha);
        require(std::is_sorted(independent.begin(),independent.end()));
        require(std::adjacent_find(independent.begin(),independent.end())==independent.end());
        for(int a:independent)for(int b:independent)require(!adj[a][b]);
        hits.emplace_back(n);
        for(int z=0;z<n;++z)for(int a:independent)put(hits.back()[z],(z-a+n)%n);
    }
    Mask all{};
    for(int i=0;i<n;++i)put(all,i);
    auto build=[&](int length,int step,int start,int pattern){
        Segment s;
        for(int i=0;i<length;++i) {
            int x=(start+i*step)%n;
            put(s.vertices,x);
            for(int j=0;j<4;++j)s.covered[j]|=hits[pattern][x][j];
        }
        return s;
    };

    // Start the shorter progression at 0, using cyclic translation. Any
    // sum of term counts smaller than k can be extended to k while keeping
    // the union size at most k. Each progression needs at most k terms
    // since after the first repeated vertex its support has stopped growing.
    std::uint64_t descriptions=0,first_pass=0,all_pass=0;
    for(int a=1;a<=k;++a)for(int b=std::max(a,k-a);b<=k;++b) {
        std::vector<Segment> left(n), right(n*n);
        for(int x=0;x<n;++x)left[x]=build(a,x,0,0);
        for(int y=0;y<n;++y)for(int j=0;j<n;++j)right[y*n+j]=build(b,y,j,0);
        for(int x=0;x<n;++x)for(int y=0;y<n;++y)for(int j=0;j<n;++j) {
            ++descriptions;
            auto const& L=left[x];auto const& R=right[y*n+j];
            if(!covers(L.covered,R.covered,all))continue;
            if(a+b>k && union_size(L.vertices,R.vertices)>k)continue;
            ++first_pass;
            bool ok=true;
            for(unsigned q=1;q<patterns.size();++q)
                if(!covers(build(a,x,0,q).covered,build(b,y,j,q).covered,all)){ok=false;break;}
            if(ok)++all_pass;
        }
    }
    std::cout<<"order "<<n<<", size cap "<<k<<", descriptions "<<descriptions
             <<", passed first orbit "<<first_pass<<", passed all "<<all_pass<<"\n";
    require(all_pass==0);
}
