// Compressed lower rank bound via graded quotient spaces, C++17.
// At degree d, carry only monomials obtained by shifting a surviving
// monomial by one variable. Every relation is a consequence of previous
// relations and the input. Completeness of the selected relations is not used.
#include <iostream>
#include <fstream>
#include <cassert>
#include <array>
#include <vector>
#include <chrono>
#include <cstdint>
#include <string>
#include <algorithm>
#include <unordered_map>
#ifndef PLAIN
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
using namespace std;
using Key=uint64_t;
using Row=vector<uint8_t>;
#ifdef INLINE_PACK
#if !defined(PACK_13) || defined(TRANSFER) || defined(IMAGE_IDEAL)
#error "INLINE_PACK requires PACK_13 and standard coordinate storage"
#endif
static int coeff13(const Row& x,int i){return (x[i>>1]>>(4*(i&1)))&15;}
#endif
#ifdef UNIT_LINEAR168
const int MAX=9; // Nine nonnegative exponents, each below 128, fit into 63 bits.
#else
const int MAX=8;
#endif
int nv,prime,invp[256],W[MAX],maxInputWeight=25;
Key unit[MAX];
static inline int keyExponent(Key k,int i){
    return int(i==0 ? k/unit[0] : (k/unit[i])&127);
}
const int missing=-1;
struct Layer {
    // key encodes all exponents including the homogenizer in radix 128.
    // Nonnegative value is a free column. -1 is not stored; -2-row is a relation.
    unordered_map<Key,int> pos;
    vector<Key> keep;
    vector<Row> reps;
#ifdef EARLY_RELEASE
    vector<vector<int>> expiry;
    vector<unsigned char> released;
    void discard(int w) {
        assert(0<=w && w<int(expiry.size()));
        for(int i:expiry[w]){
            assert(i>=0 && i<int(reps.size()) && !released[i]);
            released[i]=1;
            Row().swap(reps[i]);
        }
    }
#endif
#ifdef RECTANGLE
    int get(Key k)const {
        auto i=pos.find(k);
        return i==pos.end()?missing:i->second;
    }
#else
    int get(Key k)const {return pos.at(k);}
#endif
    int freeCount()const {return (int)keep.size();}
    const Row& rep(int id)const {assert(id<=-2);return reps[-2-id];}
    int addRow(Row r) {
#ifdef INLINE_PACK
        assert(prime==13);
        Row small((r.size()+1)/2);
        for(int i=0;i<int(r.size());i++){
            assert(r[i]<13);
            small[i/2]|=uint8_t(r[i]<<(4*(i&1)));
        }
        reps.push_back(move(small));
#else
        reps.push_back(move(r));
#endif
        return -1-(int)reps.size();
    }
    int addFree(Key k){keep.push_back(k);return freeCount()-1;}
    size_t mem()const{size_t s=0;for(const auto&r:reps)s+=r.capacity();return s;}
};
vector<Layer> all;
#ifdef PACK_13
// Retired layers are only consulted as sources by lifted(), or for keys.
// The value of every coefficient in a finalized layer is in [0,12].
static void shrink13(Layer& L){
    assert(prime==13);
    for(auto& a:L.reps){
        if(a.empty())continue;
        Row small((a.size()+1)/2);
        for(size_t i=0;i<a.size();i++){
            assert(a[i]<13);
            small[i/2]|=uint8_t(a[i]<<(4*(i&1)));
        }
        small.swap(a);
    }
}
#endif
struct Sum:vector<uint16_t>{
    using vector<uint16_t>::vector;
    unsigned bound=0;
    void allow(unsigned extra) {
        if(bound+extra>65535) {
            int i=0;
#ifndef PLAIN
            const auto inv=_mm256_set1_epi16(short(65536/prime));
            const auto p=_mm256_set1_epi16(short(prime));
            for(;i+16<=(int)size();i+=16) {
                auto y=_mm256_loadu_si256((const __m256i*)(data()+i));
                auto q=_mm256_mulhi_epu16(y,inv);
                y=_mm256_sub_epi16(y,_mm256_mullo_epi16(p,q));
                _mm256_storeu_si256((__m256i*)(data()+i),y);
            }
#endif
            for(;i<(int)size();i++)(*this)[i]%=prime;
            // Rounding 65536/p down loses strictly less than one quotient unit.
            bound=2*prime-1;
        }
        bound+=extra;
        assert(bound<=65535);
    }
};
void add(Sum& a,int c,const Row& q) {
    assert(a.size()>=q.size() && c>0 && c<prime);
    a.allow(c*(prime-1));
    int i=0,n=(int)q.size();
#ifndef PLAIN
    auto s=_mm256_set1_epi16(short(c));
    for(;i+16<=n;i+=16) {
        auto x=_mm_loadu_si128((const __m128i*)(q.data()+i));
        auto b=_mm256_cvtepu8_epi16(x);
        auto y=_mm256_loadu_si256((const __m256i*)(a.data()+i));
        auto z=_mm256_add_epi16(y,_mm256_mullo_epi16(b,s));
        _mm256_storeu_si256((__m256i*)(a.data()+i),z);
    }
#endif
    for(;i<n;i++)a[i]+=q[i]*c;
}
#ifdef INLINE_PACK
// Decode sixteen coefficients per vector. A missing upper nibble is always zero.
static void addPacked(Sum& a,int c,const Row& q){
    int n=int(q.size()*2);
    assert(n<=int(a.size())+1 && c>0 && c<13);
    if(n>int(a.size())){--n;assert(!coeff13(q,n));}
    a.allow(c*12);
    int i=0;
#ifndef PLAIN
    auto mult=_mm256_set1_epi16(short(c));
    auto mask=_mm_set1_epi8(15);
    for(;i+16<=n;i+=16){
        auto b=_mm_loadl_epi64((const __m128i*)(q.data()+i/2));
        auto mix=_mm_unpacklo_epi8(b,_mm_srli_epi16(b,4));
        auto x=_mm256_cvtepu8_epi16(_mm_and_si128(mix,mask));
        auto y=_mm256_loadu_si256((const __m256i*)(a.data()+i));
        _mm256_storeu_si256((__m256i*)(a.data()+i),_mm256_add_epi16(y,_mm256_mullo_epi16(x,mult)));
    }
#endif
    for(;i<n;++i)a[i]+=c*coeff13(q,i);
}
#endif
void applyTerm(Sum& v,int c,const Layer& L,int id) {
    if(id>=0){assert(id<(int)v.size());v.allow(c);v[id]+=c;}
#ifdef INLINE_PACK
    else addPacked(v,c,L.rep(id));
#else
    else add(v,c,L.rep(id));
#endif
}
Row pack(const Sum& a) {
    Row v(a.size());
    for(int i=0;i<(int)v.size();i++) v[i]=uint8_t(a[i]%prime);
    while(!v.empty() && !v.back())v.pop_back();
    if(v.size()+32<v.capacity())v.shrink_to_fit();
    return v;
}
void enumerate(int i,int w,Key base,vector<Key>& out){
    if(i==nv-1){
        if(w%W[i]==0)out.push_back(base+unit[i]*(w/W[i]));
        return;
    }
    for(int t=w/W[i];t>=0;--t)enumerate(i+1,w-W[i]*t,base+unit[i]*t,out);
}
int countTerms=0;
struct Discrepancy{Key key;int i,j;};
using Equation=vector<pair<Key,int>>;
vector<vector<Equation>> given;
#ifdef INPUT_TREE168
#include "input_tree168.hpp"
#endif
#ifdef DOWNWARD
#include <unordered_set>
static vector<unordered_set<Key>> required;
static void requireDivisors(int D){
    assert(nv==7 && W[0]==1 && W[5]==5 && W[6]==6 && maxInputWeight<=D);
    required.clear();
    required.resize(D+1);
    for(int d=maxInputWeight;d>25;--d){
        auto& use=required[d];
        for(const auto& eq:given[d])for(auto term:eq)use.insert(term.first);
        for(int b=0;b*6<=d;b++)for(int a=0;a*5+b*6<=d;a++)
            use.insert(unit[0]*(d-5*a-6*b)+unit[5]*a+unit[6]*b);
#ifdef READ_POINT
        // inspectEG can read every z^(d-W[i]) x_i in a one-column layer.
        for(int i=1;i<nv;i++)use.insert(unit[0]*(d-W[i])+unit[i]);
#endif
        for(Key k:use)for(int i=0;i<nv;i++)if(d-W[i]>25 && ((k/unit[i])&127))
            required[d-W[i]].insert(k-unit[i]);
    }
}
#endif
#ifdef TRANSFER
#include "transfer.hpp"
#endif
#ifdef IMAGE_IDEAL
#include "image_ideal.hpp"
#endif
#ifdef LOWER_WEIGHT
#include "lower_weight.hpp"
#ifdef WATCH168
#ifdef FIRST_TWO168
#include "watch_even168.hpp"
#else
#include "watch168.hpp"
#endif
#endif
#ifdef EXPORT_LINEAR168
#include "unit168_export.hpp"
#endif
#endif
int step(int d) {
    Layer& L=all[d];
    vector<Key> mons;
#ifdef MINIMAL168
    // A required border product has a free predecessor. Any non-border
    // discrepancy has two distinct predecessors in different components,
    // hence their common predecessor is free.
#if !defined(RECTANGLE) || !defined(INPUT_TREE168)
#error "Requires rectangular storage without extra watch positions"
#endif
    if(d>maxInputWeight){
        for(int i=0;i<nv;i++)if(W[i]<=d){
            for(Key m:all[d-W[i]].keep)mons.push_back(m+unit[i]);
            for(int j=0;j<i;j++)if(W[i]+W[j]<=d)
                for(Key m:all[d-W[i]-W[j]].keep)mons.push_back(m+unit[i]+unit[j]);
        }
        sort(mons.begin(),mons.end(),greater<Key>());
        mons.erase(unique(mons.begin(),mons.end()),mons.end());
    }else
#endif
    enumerate(0,d,0,mons); // trailing (smaller) monomials first for triangular reductions
#ifdef LOWER_WEIGHT
    arrange(mons);
#endif
#ifdef RECTANGLE
    L.pos.reserve(min<size_t>(60000,2*mons.size()));
#else
    L.pos.reserve(2*mons.size());
#endif
    // One lifted sum uses only surviving columns from a single parent.
    // The number of all original monomials is irrelevant to the accumulator.
    for(int i=0;i<nv;i++) if(d>=W[i])
        assert(uint64_t(all[d-W[i]].freeCount())*prime*prime<2000000000);
    vector<Discrepancy> pending;
    array<vector<int>,MAX> image;
    for(int i=0;i<nv;i++)if(d>=W[i])
        image[i].assign(all[d-W[i]].keep.size(),missing);
    auto lifted=[&](Sum& out,Key m,int i,int multiplier) {
        auto& P=all[d-W[i]];
        int tag=P.get(m-unit[i]);
        assert(tag<=-2);
#ifdef EARLY_RELEASE
        assert(!P.released[-2-tag]);
#endif
        const Row& r=P.rep(tag);
#ifdef PACK_13
        for(int k=0;k<2*(int)r.size();k++){
            int u=(r[k/2]>>(4*(k&1)))&15;
            if(!u)continue;
            assert(u<prime && k<P.freeCount());
            int c=multiplier==1?u:prime-u;
#else
        for(int k=0;k<(int)r.size();k++)if(r[k]){
            int c=multiplier==1?r[k]:prime-r[k];
#endif
            int &id=image[i][k];
            if(id==missing)id=L.get(P.keep[k]+unit[i]);
            assert(id!=missing);
            applyTerm(out,c,L,id);
        }
    };
    for(Key m:mons) {
        // Vertices: variables whose removal leaves a reducible monomial.
        // Use just one representative per connected component.
        int links[MAX],used=0;
#ifdef DOWNWARD
        bool border=d<=25 || required[d].count(m);
#else
        bool border=d<=maxInputWeight;
#ifdef WATCH168
        border=border || chartMonomial168(m);
#endif
#endif
        for(int i=0;i<nv;i++) if(keyExponent(m,i)){
            int v=all[d-W[i]].get(m-unit[i]);
            if(v>=0)border=true;
            else links[used++]=i;
        }
        int comp[MAX],num=0;
        for(int i=0;i<used;i++){
            int a=links[i],k=-1;
            for(int j=0;j<i;j++){
                int b=links[j];
                if(all[d-W[a]-W[b]].get(m-unit[a]-unit[b])<0){
                    if(k<0)k=comp[j];
                    else if(k!=comp[j]){
                        int old=comp[j];
                        for(int l=0;l<i;l++)if(comp[l]==old)comp[l]=k;
                    }
                }
            }
            comp[i]=k<0?num++:k;
        }
        int seen=0,first=-1;
        for(int i=0;i<used;i++)if(!(seen&(1<<comp[i]))){
            seen|=1<<comp[i];
            if(first<0)first=links[i];
            else pending.push_back({m,first,links[i]});
        }
        int val=missing;
        if(border) {
            if(first<0) val=L.addFree(m);
            else {
                Sum v(L.freeCount());
                lifted(v,m,first,1);
                val=L.addRow(pack(v));
            }
        }
#ifdef RECTANGLE
        if(val!=missing)
#endif
            L.pos.emplace(m,val);
    }
    const int n=L.freeCount();
    assert(uint64_t(n)*prime*prime*3<2000000000);
    vector<Row> elim(n);
    auto impose=[&](Sum v) {
        // pivot rows are monic and have only lower terms stored
        for(int i=n-1;i>=0;i--) {
            int c=v[i]%prime;
            if(!c)continue;
            if(elim[i].empty()) {
                elim[i].resize(i+1);
                for(int j=0;j<=i;j++)elim[i][j]=((v[j]%prime)*invp[c])%prime;
                break;
            }
            add(v,prime-c,elim[i]);
        }
    };
    for(auto& f:given[d]){
        Sum a(n);
        assert(uint64_t(f.size()+n)*prime*prime<2000000000);
        for(auto [m,c]:f){
            int id=L.get(m);
            assert(id!=missing && c>0 && c<prime);
            applyTerm(a,int(c),L,id);
        }
        impose(move(a));
    }
#ifdef INPUT_TREE168
    apply168(d,L,impose);
#endif
    for(auto [m,i,j]:pending){
        int pre=(int)all[d-W[i]].freeCount()+(int)all[d-W[j]].freeCount();
        assert(uint64_t(pre+n)*prime*prime<2000000000);
        Sum a(n);
        lifted(a,m,i,1);lifted(a,m,j,-1);
        impose(move(a));
    }
#ifdef LOWER_WEIGHT
#ifdef SHIFT_Z
    // Every L.keep[k] has all immediate predecessors free.  Divide a
    // pivot relation by z^W[i] and shift it by variable i within degree d.
    // The result uses only a border position (at most one new factor).
    if(!divideIndex && d>=1) {
#ifdef SHIFT_LIMIT
        int shifted=0;
#endif
        for(int j=n-1;j>=0;j--)if(!elim[j].empty()){
#ifdef SHIFT_LIMIT
            if(!elim[0].empty())break;  // lower() recognizes z^d
            if(shifted>=SHIFT_LIMIT)break;
#endif
            int exp=int(L.keep[j]/unit[0]);
            if(!exp)continue;
            if(j==0 && d%W[0]==0){
                assert(L.keep[0]==(d/W[0])*unit[0] && elim[0][0]==1);
                cout<<"unit at weight "<<d<<endl;
                unitFound=true;
                break;
            }
            for(int i=1;i<nv && W[i]<=exp*W[0];i++){
                if(W[i]%W[0])continue;
                const int power=W[i]/W[0];
#ifdef SHIFT_LIMIT
                if(!elim[0].empty() || shifted>=SHIFT_LIMIT)break;
                shifted++;
#endif
                Sum a(n);
                for(int k=0;k<=j;k++)if(elim[j][k]){
                    assert(L.keep[k]>=unit[0]*power);
                    Key m=L.keep[k]-unit[0]*power;
                    assert(all[d-W[i]].get(m)>=0);
                    applyTerm(a,elim[j][k],L,L.get(m+unit[i]));
                }
                impose(move(a));
            }
        }
    }
#endif
    if(!unitFound)lower(d,L,elim);
#endif
    // Express every relation on the finalized free columns.
    Layer final;
    vector<int> dst(n);
    auto convert=[&](const Row& old,int sign,int lim){
        Sum s(final.freeCount());
#ifdef INLINE_PACK
        if(sign==1){
            for(int j=0;j<2*lim;j++){
                int u=coeff13(old,j);
                if(!u)continue;
                assert(j<n);
                applyTerm(s,u,final,dst[j]);
            }
        }else
#endif
        for(int j=0;j<lim;j++)if(old[j])
            applyTerm(s,sign==1?old[j]:prime-old[j],final,dst[j]);
        return final.addRow(pack(s));
    };
    for(int j=0;j<n;j++)
        dst[j]=elim[j].empty()?final.addFree(L.keep[j]):convert(elim[j],-1,j);
    for(auto& cell:L.pos)if(cell.second>=0)cell.second=dst[cell.second];
    else if(cell.second<=-2){
        auto& q=L.reps[-2-cell.second];
        cell.second=convert(q,1,(int)q.size());
        Row().swap(q);
    }
    int nr=(int)final.reps.size();
#ifdef INPUT_TREE168
    update168(d,final,dst);
#endif
#ifdef WATCH168
    checkChart168(d,L,final);
#endif
#ifdef EXPORT_LINEAR168
    save168(d,L,final,dst);
#endif
#ifdef TRANSFER
    record_layer(d,L,final,dst,mons);
#endif
#ifdef IMAGE_IDEAL
    image_step(d,L,final);
#endif
    L.reps=move(final.reps); L.keep=move(final.keep);
#ifdef EARLY_RELEASE
    // For a reducible n having a reducible predecessor n-e_j, n+e_i never
    // needs n as its source for i>j. Both i,j are in a single component,
    // whose representative has index <=j. Keep the keys to detect this.
    L.expiry.resize(W[nv-1]+1);
    L.released.assign(L.reps.size(),0);
    for(auto [m,t]:L.pos) if(t<=-2){
        for(int j=0;j<nv;j++)if(keyExponent(m,j) && all[d-W[j]].get(m-unit[j])<0){
            L.expiry[W[j]].push_back(-2-t);break;
        }
    }
    for(int w=1;w<=min(d,W[nv-1]);w++)all[d-w].discard(w);
#endif
    countTerms+=(int)mons.size();
    if(d>=W[nv-1]) {
        auto& old=all[d-W[nv-1]];
        vector<Row>().swap(old.reps);
        vector<Key>().swap(old.keep);
    }
    if(d>=2*W[nv-1])all[d-2*W[nv-1]]=Layer();
    return nr;
}
int main(int argc,char** argv){
    assert(argc>=4);
    ifstream f(argv[1]);
    nv=stoi(argv[2])+1;
    int D=stoi(argv[3]);
#ifdef TRANSFER
    assert(argc>=8);
    transfer_init(argv[6],argv[7],D-4);
#endif
#ifdef INPUT_TREE168
    assert(nv==7 && D>=36 && D<=300); // W[1]>=3; all noninitial exponents at most 100
#else
    assert(nv>=3 && nv<=MAX && D>=25 && D<=120);
#endif
    int n=-1;
    f>>prime>>n;
#ifdef FROBENIUS
    assert(f && prime==13 && n>=1);
#else
    assert(f && prime>32 && prime<256 && n>=1);
#endif
    for(int i=1;i<prime;i++){
        for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
        assert(invp[i]);
    }
    all.resize(D+1);given.resize(D+1);
    for(int i=0;i<nv;i++) {unit[i]=Key(1)<<((nv-1-i)*7);W[i]=max(i,1);}
    if(argc>=5){W[0]=stoi(argv[4]);assert(W[0]>=1 && W[0]<=W[nv-1]);}
    if(argc>=6) {
        const string weights=argv[5];assert(int(weights.size())==nv-1);
        for(int i=1;i<nv;i++){
            W[i]=weights[i-1]-'0';
#ifdef FROBENIUS
            if(weights[i-1]=='d')W[i]=13;
#ifdef UNIT_LINEAR168
            if(weights[i-1]=='j')W[i]=19;
            assert(W[i]>=1 && W[i]<=19 && W[i]>=W[i-1]);
#else
            assert(W[i]>=1 && W[i]<=13 && W[i]>=W[i-1]);
#endif
#else
            assert(W[i]>=1 && W[i]<=9 && W[i]>=W[i-1]);
#endif
        }
    }
#ifdef INPUT_TREE168
    assert(W[0]==1 && W[1]>=3 && W[6]==13);
#endif
    for(int i=0;i<n;i++){
        int w,num; f>>w>>num;
        assert(f && num>0 && w>0 && w<=D);
        maxInputWeight=max(maxInputWeight,w);
        Equation eq;
        for(int j=0;j<num;j++){
            int deg=w;
            Key key=0;
            for(int k=1;k<nv;k++){
                int e;f>>e;assert(f && e>=0 && e<=w);
                key+=e*unit[k];deg-=e*W[k];
            }
            int a;f>>a;
            assert(f && deg>=0 && a>=0 && a<prime);
            assert(deg%W[0]==0);
            if(a)eq.emplace_back(key+(deg/W[0])*unit[0],a);
        }
        given[w].push_back(move(eq));
    }
#ifdef INPUT_TREE168
    install168(D);
#endif
    auto start=chrono::steady_clock::now();
#ifdef IMAGE_IDEAL
    image_init(argv[6],argv[7]);
#endif
#ifdef LOWER_WEIGHT
#ifdef EXPORT_LINEAR168
    assert(argc==9 && W[0]==1);
#else
#ifdef FIRST_TWO168
#if !defined(ORDINARY_UNITS)
#error "FIRST_TWO168 requires ordinary unit flags"
#endif
    assert(argc==8 && W[0]==2 && nv==8);
#else
    assert((argc==7 || argc==8) && W[0]==1);
#endif
#endif
    const int maxPass=stoi(argv[6]);
    string order(maxPass,'0');
    size_t addedTerms=0;
    if(argc>=8){
#ifdef ORDINARY_UNITS
        string opts=argv[7];
        assert(opts.substr(0,3)=="uv:" && int(opts.size())==maxPass+3);
        order=opts.substr(3);
        for(char c:order)assert('0'<=c&&c<'0'+nv);
#elif defined(POLE)
        string opts=argv[7];
        assert(nv==8 && W[6]==7 && W[7]==13);
        assert(opts.substr(0,3)=="hv:" && int(opts.size())==maxPass+3);
        order=opts.substr(3);
        for(char c:order)assert(c=='6'||c=='7');
#else
        string opts=argv[7];testEG=true;
        assert(nv==7 && W[5]==5 && W[6]==6);
        if(opts!="eg"){
            assert(opts.substr(0,3)=="eg:" && int(opts.size())==maxPass+3);
            order=opts.substr(3);
            for(char c:order)assert(c=='0'||c=='5'||c=='6');
        }
#endif
    }
    for(int pass=0;pass<maxPass;pass++){
        divideIndex=order[pass]-'0';
        all.clear();all.resize(D+1);
        nlower=nadded=0;resumeWeight=D;
#ifdef EXPORT_LINEAR168
        if(pass+1==maxPass){assert(argc==9 && !divideIndex); output168.open(argv[8]);assert(output168);collect168=true;}
#endif
#ifdef DOWNWARD
        requireDivisors(D);
#endif
#endif
    for(int d=0;d<=D;d++){
        int nr=step(d);
#ifdef LOWER_WEIGHT
        if(!unitFound)inspectEG(d,all[d]);
        if(unitFound) return 0;
#endif
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
#if defined(PACK_13) && !defined(INLINE_PACK)
        shrink13(all[d]);
#endif
        size_t mem=0;for(auto& h:all)mem+=h.mem();
#ifndef ALL_DEGREES
        if((d>=25 && (d%4==0 || (d%2==1 && d>=65)))||d==D)
#endif
            cout<<d<<" dim_bound "<<all[d].freeCount()<<" relations "<<nr
                <<" storageKiB "<<mem/1024<<" seconds "<<sec<<endl;
        if(sec>235 || mem>290000000)return 3;
    }
#ifdef LOWER_WEIGHT
    cout<<"pass "<<pass<<" new "<<nlower<<" terms "<<nadded<<" first "<<resumeWeight<<endl;
    if(!nlower && order.find_first_not_of(order[pass],pass+1)==string::npos)break;
    addedTerms+=nadded;
    if(addedTerms>9500000)return 3;
    }
#endif
#ifdef RECTANGLE
    cout<<"weight "<<D<<" stored "<<all[D].pos.size()<<" codimension at most "<<all[D].freeCount()<<endl;
#else
    cout<<"weight "<<D<<" columns "<<all[D].pos.size()<<" codimension at most "<<all[D].freeCount()<<endl;
#endif
    return 0;
}
