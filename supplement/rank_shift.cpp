// Lower bound on Macaulay rank. Only row shifts and row operations are used.
// Usage: rank_shift.exe tmp/audit14.txt 51
// Compile with assertions enabled and a compiler supporting C++17 and AVX2.
// -DPLAIN removes AVX2 intrinsics. Every coefficient fits in one byte.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <string>
#include <chrono>
#ifndef PLAIN
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
using namespace std;
using Exp=array<int,4>;
int wt(const Exp& x) {return x[0]+2*x[1]+3*x[2]+4*x[3];}
struct Term { Exp x; int c; };
struct Block {int begin; uint8_t val[16];};
struct Pivot {int head=-1; vector<Block> tail;};
int main(int argc,char** argv) {
    assert(argc==3);
    const int D=stoi(argv[2]);
    assert(25<=D && D<=54);
    int p=-1,n=-1;
    ifstream input(argv[1]);
    input>>p>>n;
    assert(input && 32<p && p<256 && n==6);
    vector<int> inv(p);
    for(int i=1;i<p;i++){
        for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
        assert(inv[i]);
    }
    vector<vector<Term>> fc(n);
    vector<int> w(n);
    for(int i=0;i<n;i++){
        int L;
        input>>w[i]>>L;
        assert(input && w[i]>0 && w[i]<=25 && L>0);
        for(int k=0;k<L;k++){
            Term t;
            for(auto &z:t.x){input>>z;assert(z>=0);}
            input>>t.c;
            assert(input && wt(t.x)<=w[i] && 0<=t.c && t.c<p);
            if(t.c)fc[i].push_back(t);
        }
    }
    vector<Exp> mons;
    map<Exp,int> idx;
    // One basis vector per q^x. The omitted power of the fifth variable is D-wt(x).
    for(int j=0;j<=D;j++)
    for(int a=j;a>=0;a--)
    for(int b=(j-a)/2;b>=0;b--)
    for(int d=0;4*d<=j-a-2*b;d++){
        int rest=j-a-2*b-4*d;
        if(rest%3)continue;
        Exp x={a,b,rest/3,d};
        idx[x]=(int)mons.size();
        mons.push_back(x);
    }
    int m=(int)mons.size();
    assert(m==(int)idx.size() && 1LL*(m+1)*p*p<INT32_MAX);
    vector<Pivot> basis(m);
    vector<int> buf(m+16);
    int rank=0, nr=0;
    size_t blocks=0;
    auto start=chrono::steady_clock::now();

    auto reduceRow=[&](const vector<Term>&g,const Exp& shift,int degree) {
        ++nr;
                int top=-1;
                for(auto &t:g){
                    auto y=t.x;
                    for(int k=0;k<4;k++)y[k]+=shift[k];
                    assert(wt(y)<=degree); int j=idx.at(y);
                    buf[j]+=t.c;
                    top=max(j,top);
                }
                for(int j=top;j>=0;--j){
                    if(!buf[j])continue;
                    int c=buf[j]%p;
                    buf[j]=0;
                    if(!c)continue;
                    auto& r=basis[j];
                    if(r.head<0){
                        r.head=j;
                        int mu=inv[c];
                        for(int j0=0;j0<j;j0+=16){
                            Block block{j0,{}};
                            int any=0;
                            for(int k=j0;k<min(j,j0+16);k++){
                                auto z=buf[k]%p*mu%p;
                                block.val[k-j0]=static_cast<uint8_t>(z);
                                any|=z;
                                buf[k]=0;
                            }
                            if(any){r.tail.push_back(block);blocks++;}
                        }
                        rank++;
                        return j;
                    }
                    int mul=p-c;
#ifndef PLAIN
                    const __m256i s=_mm256_set1_epi32(mul);
#endif
                    for(const auto& block:r.tail){
                        int* row=buf.data()+block.begin;
#ifdef PLAIN
                        for(int k=0;k<16;k++)row[k]+=mul*block.val[k];
#else
                        for(int k=0;k<16;k+=8){
                            auto u=_mm_loadl_epi64((const __m128i*)(block.val+k));
                            auto v=_mm256_cvtepu8_epi32(u);
                            auto old=_mm256_loadu_si256((const __m256i*)(row+k));
                            auto h=_mm256_add_epi32(old,_mm256_mullo_epi32(s,v));
                            _mm256_storeu_si256((__m256i*)(row+k),h);
                        }
#endif
                    }
                }
        return -1;
    };
    // A record stands for a normalized pivot in the original ideal,
    // obtainable with degree at most d, hence valid at any later degree.
    struct Record { int d,j; vector<Term> terms; };
    struct Job {int id; Exp shift; };
    vector<Record> gen;
    vector<vector<Job>> multiples(D+1),pairs(D+1);
    vector<int> earliest(m,D+1);
    const Exp zero{};
    auto record=[&](int d,int j){
        if(j<0)return;
        Exp e=mons[j];
        int slack=d-wt(e);
        assert(slack>=0);
        Record r{d,j,{{e,1}}};
        for(auto& blk:basis[j].tail)
            for(int k=0;k<16;k++)
                if(blk.val[k])r.terms.push_back({mons[blk.begin+k],blk.val[k]});
        int id=(int)gen.size();
        // Schedule one cheap pivot for each new leading monomial.
        for(auto& h:mons){
            int dd=d+wt(h);
            if(dd>D)break;
            if(dd==d)continue;
            Exp f=e;
            for(int k=0;k<4;k++)f[k]+=h[k];
            int j2=idx.at(f);
            if(basis[j2].head<0 && earliest[j2]>dd){
                multiples[dd].push_back({id,h});
                earliest[j2]=dd;
            }
        }
        // Additional rows selected by minimal common multiples. We only
        // certify a lower bound, so discarded pairs need no completeness claim.
        vector<pair<int,Exp>> shifts;
        for(const Record& b:gen){
            const Exp &l=mons[b.j];
            Exp h;
            for(int k=0;k<4;k++)h[k]=max(l[k]-e[k],0);
            int z=max(0,b.d-wt(l)-slack);
            if(d+wt(h)+z<=D)shifts.push_back({z,h});
        }
        sort(shifts.begin(),shifts.end());
        vector<pair<int,Exp>> chosen;
        for(auto& sh:shifts){
            auto [z,h]=sh;
            bool skip=false;
            for(auto& [u0,u]:chosen){
                if(u0<=z && u[0]<=h[0] && u[1]<=h[1] && u[2]<=h[2] && u[3]<=h[3]){
                    skip=true;break;
                }
            }
            if(skip)continue;
            chosen.push_back(sh);
            int dd=d+wt(h)+z;
            if(dd>d)pairs[dd].push_back({id,h});
        }
        gen.push_back(std::move(r));
    };
    for(int d=0;d<=D;d++){
        for(auto& job:multiples[d]){
            auto& b=gen[job.id];
            Exp head=mons[b.j];
            assert(b.d+wt(job.shift)<=d);
            for(int k=0;k<4;k++)head[k]+=job.shift[k];
            int j=idx.at(head);
            if(basis[j].head<0){
                int pivot=reduceRow(b.terms,job.shift,d);
                assert(pivot==j);
            }
        }
        for(int i=0;i<n;i++)if(w[i]==d)record(d,reduceRow(fc[i],zero,d));
        for(auto& job:pairs[d]){
            auto& b=gen[job.id];
            assert(b.d+wt(job.shift)<=d);
            int pivot=reduceRow(b.terms,job.shift,d);
            record(d,pivot);
        }
        if(d==D || d%6==0 && d>=36)
            cout<<"d "<<d<<" lower rank "<<rank<<" generators "<<gen.size()
                <<" processed "<<nr<<" blocks "<<blocks<<" sec "
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(blocks>12000000)return 3;
    }
    cout<<"prime "<<p<<" degree "<<D<<" columns "<<m<<" rank at least "<<rank
        <<" codimension at most "<<m-rank<<endl;
}

