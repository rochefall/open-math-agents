// Lower bounds for the integrated Bernoulli independence probability.
// For each root N<=26, the common denominator of all states is (N+1)!.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <map>
#include <tuple>
#include <iostream>
#include <string>
#include <vector>

using Integer = unsigned __int128;
constexpr int Limit = 26;
constexpr int EdgeLimit = Limit * Limit / 4;
constexpr Integer Infinity = ~Integer(0);
using Poly = std::array<std::uint64_t, Limit+1>;

struct Entry {
    bool feasible = false;
    Poly coefficient{};
};
struct Branch { int degree, remaining, minimum, maximum; };
std::array<Integer,Limit+2> factorial;
std::uint64_t choose[Limit+1][Limit+1]{};
Entry poly[Limit+1][EdgeLimit+1][Limit+1];
std::vector<Branch> branches[Limit+1][EdgeLimit+1][Limit+1];
std::string to_string(Integer n) {
    if (!n) return "0";
    std::string s;
    while (n) { s.push_back('0'+n%10); n/=10; }
    std::reverse(s.begin(),s.end());
    return s;
}

void prepare(int max_order) {
    factorial[0]=1;
    for(int i=1;i<=max_order+1;++i) factorial[i]=factorial[i-1]*i;
    for(int d=0;d<=max_order;++d) {
        choose[d][0]=choose[d][d]=1;
        for(int i=1;i<d;++i) choose[d][i]=choose[d-1][i-1]+choose[d-1][i];
        for(int e=0;e<=d*d/4;++e) for(int c=0;c<=max_order;++c) {
            Entry &entry=poly[d][e][c];
            if(!e) {
                entry.feasible=true;
                std::copy(choose[d],choose[d]+d+1,entry.coefficient.begin());
                continue;
            }
            if(2*e>d*c) continue;
            entry.coefficient.fill(UINT64_MAX);
            for(int k=(2*e+d-1)/d;k<=std::min({c,d-1,e});++k) {
                const auto &a=poly[d-1][e-k][k];
                if(!a.feasible) continue;
                int r=d-k-1, lo=std::max(0,e-k-k*r), hi=std::min({e-k,r*r/4,r*k-(e-k)});
                if(lo>hi) continue;
                bool ok=false;
                for(int f=lo;f<=hi;++f) {
                    const auto &b=poly[r][f][k];
                    if(!b.feasible) continue;
                    ok=true;
                    for(int i=0;i<=d;++i) {
                        auto x = (i<d?a.coefficient[i]:0) + (i>0 && i<=r+1?b.coefficient[i-1]:0);
                        entry.coefficient[i]=std::min(entry.coefficient[i],x);
                    }
                }
                if(ok) {
                    entry.feasible=true;
                    branches[d][e][c].push_back({k,r,lo,hi});
                }
            }
            if(entry.feasible && d>=3) {
                int k=2*e/d, remainder=2*e%d;
                long long lower=static_cast<long long>(choose[d][3])-(d-2)*e
                    +(d-remainder)*k*(k-1)/2+remainder*k*(k+1)/2;
                if(lower>0) entry.coefficient[3]=std::max(entry.coefficient[3],std::uint64_t(lower));
            }
        }
    }
}

struct Solver {
    int root;
    int average_depth;
    using Signed=__int128;
    std::map<std::tuple<int,int,int,int,int>,Integer> average_memo;
    std::vector<std::vector<Integer>> memo;
    Solver(int n,int depth=0):root(n),average_depth(depth),memo(n+1) {
        for(int d=0; d<=n; ++d)
            memo[d].assign((d*d/4+1)*(n+1)*(n-d+1),0);
    }
    struct AverageRow {int k,y; Integer weight;};
    Integer average(int d,int e,int c,int a,int mi) {
        auto key=std::make_tuple(d,e,c,a,mi);
        if(auto it=average_memo.find(key);it!=average_memo.end()) return it->second;
        std::vector<AverageRow> rows;
        for(int k=mi;k<=std::min({c,d-1,e});++k) {
            Integer left=solve(d-1,e-k,c,a);
            if(left==Infinity) continue;
            int r=d-k-1;
            int lo=std::max({0,e-k-k*r,e-k-k*(c-1),r*mi-(e-k)});
            int hi=std::min({e-k,r*r/4,r*c-(e-k),e-k*mi});
            for(int f=lo;f<=hi;++f) {
                Integer right=solve(r,f,c,a+1);
                if(right!=Infinity) rows.push_back({k,f+k*k-e,left+right});
            }
        }
        if(rows.empty()) return average_memo[key]=0;
        Signed mass=0;
        for(const auto &row:rows) mass=std::max(mass,(Signed)row.weight);
        // For fixed slope, minimize over all distributions of degrees with
        // mean 2e/d. A two-point distribution realizes the linear minimum.
        auto certificate=[&](Signed slope) {
            Signed z[Limit+1]; bool seen[Limit+1]{};
            for(const auto &row:rows) {
                Signed val=(Signed)row.weight-slope*row.y;
                if(!seen[row.k] || val<z[row.k]) {seen[row.k]=true;z[row.k]=val;}
            }
            if(!seen[mi] || !seen[c]) return Signed(0);
            int forced=(c==mi?1:2), remaining=d-forced;
            int required=2*e-c-(c==mi?0:mi);
            Signed fixed=z[c]+(c==mi?0:z[mi]);
            Signed best=Signed(1)<<120;
            if(remaining==0) return fixed/d;
            for(int i=mi;i<=c && remaining*i<=required;++i) {
                if(!seen[i]) continue;
                for(int j=i;j<=c;++j) if(remaining*j>=required && seen[j]) {
                    // The forced extrema are counted once; the other d−2
                    // vertices may have those degrees again.
                    Signed numerator=i==j?fixed+remaining*z[i]:
                        fixed*(j-i)+(remaining*j-required)*z[i]+(required-remaining*i)*z[j];
                    Signed denominator=d*(i==j?1:j-i);
                    Signed value=numerator/denominator;
                    if(numerator<0 && numerator%denominator) --value;
                    best=std::min(best,value);
                }
            }
            return best==(Signed(1)<<120)?Signed(0):best;
        };
        // Every evaluated slope is a rigorous lower bound. Ternary search
        // selects among certificates; optimality of its choice is unnecessary.
        Signed lo=-mass,hi=mass,best=certificate(0);
        for(int it=0;it<64 && hi-lo>2;++it) {
            Signed first=lo+(hi-lo)/3,second=hi-(hi-lo)/3;
            Signed a=certificate(first),b=certificate(second);
            best=std::max({best,a,b});
            if(a<b) lo=first; else hi=second;
        }
        best=std::max(best,certificate((lo+hi)/2));
        return average_memo[key]=best>0?Integer(best):Integer(0);
    }
    Integer conditioned_branch(int d,int e,int c,int mi,int k,int a) {
        Integer left=solve(d-1,e-k,c,a);
        if(left==Infinity) return Infinity;
        int r=d-k-1;
        int lo=std::max({0,e-k-k*r,e-k-k*(c-1),r*mi-(e-k)});
        int hi=std::min({e-k,r*r/4,r*c-(e-k),e-k*mi});
        Integer right=Infinity;
        for(int f=lo;f<=hi;++f) right=std::min(right,solve(r,f,c,a+1));
        return right==Infinity?Infinity:left+right;
    }
    Integer solve(int d,int e,int cap,int a) {
        if(!poly[d][e][cap].feasible) return Infinity;
        int b=root-d-a;
        auto &value=memo[d][(e*(root+1)+cap)*(root-d+1)+a];
        if(value) return value;
        Integer coeff_bound=0;
        for(int i=0;i<=d;++i)
            coeff_bound += poly[d][e][cap].coefficient[i]*factorial[a+i]*factorial[b+d-i];
        if(!e) return value=coeff_bound;
        Integer best=Infinity;
        for(const auto &br:branches[d][e][cap]) {
            Integer left=solve(d-1,e-br.degree,br.degree,a);
            assert(left!=Infinity);
            if(left>=best) continue;
            Integer right=Infinity;
            for(int f=br.minimum;f<=br.maximum;++f)
                right=std::min(right,solve(br.remaining,f,br.degree,a+1));
            assert(right!=Infinity);
            Integer branch=left+right;
            if(average_depth && d+average_depth>root && e>=8 && branch<best) {
                int c=br.degree;
                Integer cond=Infinity;
                for(int mi=0;mi<=2*e/d;++mi) {
                    if (d*mi+c-mi>2*e || d*c-c+mi<2*e) continue;
                    Integer candidate=std::max(conditioned_branch(d,e,c,mi,c,a),
                                               conditioned_branch(d,e,c,mi,mi,a));
                    if(candidate>=cond) continue;
                    candidate=std::max(candidate,average(d,e,c,a,mi));
                    cond=std::min(cond,candidate);
                }
                branch=std::max(branch,cond);
            }
            best=std::min(best,branch);
        }
        return value=std::max(coeff_bound,best);
    }
};

int main(int argc,char**argv) {
    int max_order=argc>1?std::stoi(argv[1]):26;
    int cap=argc>2?std::stoi(argv[2]):max_order;
    assert(0<=cap && cap<=Limit && max_order<=Limit);
    prepare(max_order);
    int depth=argc>4?std::stoi(argv[4]):0;
    if(argc>3 && std::stoi(argv[3])>=0) {
        int e=std::stoi(argv[3]);
        Solver solver(max_order,depth);
        std::cout<<max_order<<" "<<e<<" "<<to_string(solver.solve(max_order,e,cap,0))<<" "<<to_string(factorial[max_order+1])<<"\n";
        return 0;
    }
    for(int d=0;d<=max_order;++d) {
        Solver solver(d,depth);
        for(int e=0;e<=d*d/4;++e) {
            int c=std::max(0,std::min(cap,d-1));
            Integer z=solver.solve(d,e,c,0);
            if(z!=Infinity) std::cout<<d<<" "<<e<<" "<<to_string(z)<<" "<<to_string(factorial[d+1])<<"\n";
        }
    }
}
