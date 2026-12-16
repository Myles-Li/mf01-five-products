// Independent homogeneous rank bound for high sums. No project headers.
// Uses the commutativity equations for survivor slots only.
// cl /O2 /arch:AVX2 /EHsc /std:c++17 highrank.cpp
#include <vector>
#include <array>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <iostream>
#include <string>
#include <fstream>
#include <cassert>
#include <cstdint>
#include <chrono>
#include <immintrin.h>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using Key=uint64_t;
using byte_t=uint8_t;
using Vec=vector<byte_t>;
const Key ONE=1;
int p,n,D,W[6],inv[257];
Key stepkey[6];
struct Row {
    int unit=-1; // -1 for combination, -2 if retired
    Vec coeff;
};
struct Stage {
    vector<Key> free;
    unordered_map<Key,Row> rows;
    array<vector<Row*>,6> expiry;
    bool survives(Key k) const {
        auto it=rows.find(k);return it!=rows.end() && it->second.unit>=0;
    }
    const Row& read(Key k)const{return rows.at(k);}
};
using Eq=vector<pair<Key,int>>;
vector<vector<Eq>> input;
vector<Stage> saved;
using Word=uint16_t;
struct Acc {
    vector<Word> r;
    uint32_t bound;
    Acc(int h):r(h),bound(0){}
    void grow(int amount){
        if(bound+amount>65535){
            int k=0;
#ifndef SCALAR
            // Conservative reduction using floor((2^16-1)/p).
            auto f=_mm256_set1_epi16(short(65535/p));
            auto u=_mm256_set1_epi16(short(p));
            for(;k+16<=int(r.size());k+=16) {
                auto t=_mm256_loadu_si256((const __m256i*)&r[k]);
                auto a=_mm256_mulhi_epu16(t,f);
                _mm256_storeu_si256((__m256i*)&r[k],_mm256_sub_epi16(t,_mm256_mullo_epi16(a,u)));
            }
#endif
            for(;k<int(r.size());++k)r[k]%=p;
            bound=2*p;
        }
        bound+=amount;
        assert(bound<=65535);
    }
    void add(const Vec& v,int a){
        if(v.empty())return;
        assert(0<a && a<p && v.size()<=r.size());
        grow((p-1)*a);
        int k=0;
#ifndef SCALAR
        auto factor=_mm256_set1_epi16(short(a));
        for(;k+16<=int(v.size());k+=16){
            auto v8=_mm_loadu_si128((const __m128i*)&v[k]);
            auto delta=_mm256_mullo_epi16(_mm256_cvtepu8_epi16(v8),factor);
            auto base=_mm256_loadu_si256((const __m256i*)&r[k]);
            _mm256_storeu_si256((__m256i*)&r[k],_mm256_add_epi16(base,delta));
        }
#endif
        for(;k<int(v.size());k++)r[k]+=v[k]*a;
    }
    void add(const Row& v,int a){
        if(v.unit<0){add(v.coeff,a);return;}
        assert(0<a&&a<p&&v.unit<int(r.size()));
        grow(a);r[v.unit]+=a;
    }
    Vec take(int count,int mult=1){
        assert(count<=int(r.size()) && 0<mult&&mult<p);
        while(count>0&&r[count-1]%p==0)--count;
        Vec z(count);
        for(int i=0;i<count;i++)z[i]=(r[i]*mult)%p;
        return z;
    }
};

void allkeys(vector<Key>& out,int d,int i,Key m) {
    if(i==n) {if(!d)out.push_back(m);return;}
    for(int j=0;j*W[i]<=d;j++)allkeys(out,d-j*W[i],i+1,m+j*stepkey[i]);
}
void layer(int d){
    auto& L=saved[d];
    vector<Key> events;
    if(d<=25) allkeys(events,d,0,0);
    else {
        // Every product of a survivor by one variable.
        for(int i=0;i<n;i++)
            for(auto u:saved[d-W[i]].free)events.push_back(u+stepkey[i]);
        // Further commutativity relations from two-step products.
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            for(auto u:saved[d-W[i]-W[j]].free) {
                if(saved[d-W[i]].survives(u+stepkey[j]))continue;
                if(saved[d-W[j]].survives(u+stepkey[i]))continue;
                events.push_back(u+stepkey[j]+stepkey[i]);
            }
    }
    sort(events.begin(),events.end(),greater<Key>());
    events.erase(unique(events.begin(),events.end()),events.end());
    L.rows.reserve(events.size()*2+1);
    array<vector<const Row*>,6> slot;
    for(int i=0;i<n;i++) if(W[i]<=d)
        slot[i].resize(saved[d-W[i]].free.size(),nullptr);
    auto multiply=[&](Acc& out,Key u,int i,int sign) {
        const auto& H=saved[d-W[i]];
        const Row& prev=H.read(u-stepkey[i]);
        assert(prev.unit==-1 && prev.coeff.size()<=H.free.size());
        for(size_t k=0;k<prev.coeff.size();++k){
            int a=prev.coeff[k];if(!a)continue;
            auto& w=slot[i][k];
            if(w==nullptr) {
                auto key=H.free[k]+stepkey[i];
                assert(key>u);
                w=&L.read(key);
            }
            out.add(*w,sign>0?a:p-a);
        }
    };
    struct Job {Key key; int i,j;};
    vector<Job> jobs;
    for(Key m:events){
        int mask=0;
        bool store=d<=25;
        for(int i=0;i<n;i++)if(m & (255*stepkey[i])){
            if(saved[d-W[i]].survives(m-stepkey[i]))store=true;
            else mask|=(1<<i);
        }
        if(!mask){
            auto& r=L.rows[m];
            r.unit=(int)L.free.size();L.free.push_back(m);
            continue;
        }
        // Use one representative per connected component. Skip redundant
        // equations, which is safe since we claim only an upper bound.
        int reps[6],nb=0;
        while(mask){
            int seed=0;
            while(!(mask&(1<<seed)))++seed;
            reps[nb++]=seed;
            int todo=(1<<seed);
            mask^=todo;
            while(todo){
                int j=0;while(!(todo&(1<<j)))++j;
                todo^=1<<j;
                for(int i=0;i<n;++i)if(mask&(1<<i)){
                    if(saved[d-W[i]-W[j]].survives(m-stepkey[i]-stepkey[j])) continue;
                    mask^=1<<i;todo|=1<<i;
                }
            }
        }
        if(store) {
            Acc v((int)L.free.size());
            multiply(v,m,reps[0],1);
            L.rows[m].coeff=v.take((int)L.free.size());
        }
        for(int j=1;j<nb;j++)jobs.push_back({m,reps[0],reps[j]});
    }

    int k=(int)L.free.size();
    vector<Vec> solve(k);
    auto eliminate=[&](Acc& v) {
        for(int j=k-1;j>=0;--j) {
            int c=v.r[j]%p;
            if(!c)continue;
            if(solve[j].empty()){
                solve[j]=v.take(j+1,p-inv[c]);
                assert(solve[j].back()==p-1);
                return;
            }
            v.add(solve[j],c);
        }
    };
    // Reverse the order of relation insertions. Each is a true relation.
    for(auto j=jobs.rbegin();j!=jobs.rend();++j){
        Acc v(k);
        multiply(v,j->key,j->j,1);
        auto x=L.rows.find(j->key);
        if(x==L.rows.end())multiply(v,j->key,j->i,-1);
        else v.add(x->second,p-1);
        eliminate(v);
    }
    for(const auto& eq:input[d]){
        Acc v(k);
        for(auto t:eq)v.add(L.read(t.first),t.second);
        eliminate(v);
    }
    vector<Key> out;
    vector<Row> subst(k);
    auto apply=[&](const Vec& coeff,int end){
        Acc acc((int)out.size());
        for(int j=0;j<end;j++)if(coeff[j])
            acc.add(subst[j],coeff[j]);
        return acc.take((int)out.size());
    };
    for(int i=0;i<k;i++){
        if(solve[i].empty()){
            subst[i].unit=(int)out.size();
            out.push_back(L.free[i]);
        }else subst[i].coeff=apply(solve[i],i);
    }
    for(auto& x:L.rows){
        Row& r=x.second;
        if(r.unit>=0)r=subst[r.unit];
        else r.coeff=apply(r.coeff,(int)r.coeff.size());
    }
    L.free.swap(out);
    // A reducible predecessor j forces a smaller connected
    // representative for any future multiplication i>j.
    for(auto& x:L.rows)if(x.second.unit<0){
        int expiry=W[n-1];
        for(int j=0;j<n;j++)if(x.first & (255*stepkey[j]))
            if(!saved[d-W[j]].survives(x.first-stepkey[j]))
                expiry=min(expiry,max(W[0],W[j]));
        L.expiry[expiry].push_back(&x.second);
    }
    for(int j=1;j<=min(d,W[n-1]);j++){
        for(Row* r:saved[d-j].expiry[j]){
            assert(r->unit==-1);
            Vec().swap(r->coeff);r->unit=-2;
        }
    }
    if(d>=2*W[n-1])saved[d-2*W[n-1]]=Stage();
}
int main(int argc,char** argv){
    assert(argc==6);
    ifstream in(argv[1]);
    int count;
    in>>p>>count;
    assert(in&&p>32&&p<256&&count>0);
    n=1+stoi(argv[2]);D=stoi(argv[3]);
    int zz=stoi(argv[4]),expect=stoi(argv[5]);
    assert(n>=4&&n<=6&&D>=25&&D<96&&(zz==1||zz==2));
    for(int i=1;i<p;i++){
        for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
        assert(inv[i]);
    }
    for(int i=0;i<n;i++){
        stepkey[i]=ONE<<((n-1-i)*8);
        W[i]=i?i:zz;
    }

    input.resize(D+1);saved.resize(D+1);
    for(int k=0;k<count;k++){
        int d,N;
        in>>d>>N;assert(in&&d>0&&d<=25&&N>0);
        Eq eq;
        for(int j=0;j<N;j++){
            Key key=0;int w=d;
            for(int i=1;i<n;i++){
                int v;in>>v;assert(in&&v>=0&&v<=d);
                key+=v*stepkey[i];w-=v*W[i];
            }
            int c;
            in>>c;assert(in&&w>=0&&w%zz==0&&0<c&&c<p);
            key+=(w/zz)*stepkey[0];
            eq.emplace_back(key,c);
        }
        input[d].push_back(move(eq));
    }
    string extra;assert(!(in>>extra));
    auto start=chrono::steady_clock::now();
    for(int d=0;d<=D;d++){
        layer(d);
        if(d%10==0||d==D) {
            long long bytes=0;
            for(auto& x:saved) for(auto& v:x.rows)bytes+=v.second.coeff.capacity();
            cout<<d<<" columns "<<saved[d].free.size()<<" MB "<<bytes/1000000.0<<" time "
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
            if(bytes>200000000)return 5;
        }
    }
    cout<<"cap "<<saved[D].free.size()<<endl;
    return (int)saved[D].free.size()==expect?0:1;
}
