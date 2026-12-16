// MF-01. Relative weighted front, sample the polynomial matrix at fixed b.
// The chosen rows can later be replayed over F13[b]. No division by b.
// Input in fixed_b168 format, already specialized. One thread.
#include <array>
#include <algorithm>
#include <unordered_map>
#include <iostream>
#include <cstdio>
#include <string>
#include <chrono>
#include <vector>
#include <cassert>
#include <fstream>
#include <cstdint>
#include <immintrin.h>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
using K=uint64_t;
using V=vector<uint16_t>;
using Vec=vector<unsigned>;
inline int field(int a,int b=0){return a+256*b;}
inline int plusE(int a,int b){return ((a+b)&255)%13+256*(((a+b)>>8)%13);}
inline int timesE(int a,int b){
    return field(((a&255)*(b&255)+2*(a>>8)*(b>>8))%13,
        ((a>>8)*(b&255)+(a&255)*(b>>8))%13);
}
inline int negE(int x){return timesE(12,x);}
inline int valE(unsigned x){return field((x&65535)%13,(x>>16)%13);}
inline unsigned accE(int x){return (x&255)+((x>>8)<<16);}
constexpr int W[]={3,4,5,6,7,13};
constexpr int inv[]={0,1,7,9,10,8,11,2,5,3,4,6,12};
constexpr K unit(int i){return K(1)<<(7*(5-i));}
inline int expi(K m,int i){return int(m/unit(i)&127);}
inline int wt(K m){int d=0;for(int i=0;i<6;i++)d+=expi(m,i)*W[i];return d;}
int pad(int n){return (n+15)&~15;}
using Clk=chrono::steady_clock;
auto start=Clk::now();
double seconds(){return chrono::duration<double>(Clk::now()-start).count();}
struct Acc{
    int cnt=0;
    Vec a;
    Acc(int n):a(pad(n)){}
    void prepare(){
        if(cnt++>=220){for(auto&x:a)x=accE(valE(x));cnt=1;}
    }
    void add(const V&v,int s){
        if(!s||v.empty())return;
        assert(v.size()<=a.size()&&s>0&&(s&255)<13&&(s>>8)<13&&!(v.size()&15));prepare();
        auto l=_mm256_set1_epi16(short(field(s&255,2*(s>>8)%13)));
        auto h=_mm256_set1_epi16(short(field(s>>8,s&255)));
        for(int j=0;j<int(v.size());j+=16){
            auto x=_mm256_loadu_si256((const __m256i*)(v.data()+j));
            auto y=_mm256_maddubs_epi16(x,l);
            auto z=_mm256_maddubs_epi16(x,h);
            auto u=_mm256_unpacklo_epi16(y,z);
            auto w=_mm256_unpackhi_epi16(y,z);
            auto b=(__m256i*)(a.data()+j);
            auto d=_mm256_add_epi16(_mm256_loadu_si256(b),_mm256_permute2x128_si256(u,w,0x20));
            auto e=_mm256_add_epi16(_mm256_loadu_si256(b+1),_mm256_permute2x128_si256(u,w,0x31));
            _mm256_storeu_si256(b,d);_mm256_storeu_si256(b+1,e);
        }
    }
    V packed(int n,int s=1)const{
        assert(n<=int(a.size()));
        while(n&&valE(a[n-1])==0)n--;
        V x(pad(n));for(int j=0;j<n;j++)x[j]=uint16_t(timesE(valE(a[j]),s));
        return x;
    }
};
struct Rep{
    int id=-1;
    V v;
    void add(Acc&x,int t)const{
        if(id<0){x.add(v,t);return;}
        assert(id<int(x.a.size()));x.prepare();x.a[id]+=accE(t);
    }
};
struct Stage{
    vector<K> keep;
    unordered_map<K,Rep> rep;
};
constexpr int maxD=210;
Stage sta[maxD+1];
vector<K> labels;
vector<int> dims;
const Rep& get(K m){
    return sta[wt(m)].rep.at(m);
}
struct Node{
    int eq=-1,real=0;
    int val=0;
    vector<pair<int,int>> child;
    Rep rep;
};
vector<Node> nodes;
vector<int> sched[maxD+1];
using Poly=vector<pair<K,int>>;
int make_node(Poly&&p,int eq,int schedD=-1){
    int id=int(nodes.size());nodes.emplace_back();nodes[id].eq=eq;
    array<Poly,6> sub;int d=0;
    for(auto [m,r]:p){
        if(!m){nodes[id].val=r;continue;}
        d=max(d,wt(m));
        int i=0;while(!expi(m,i))i++;
        sub[i].emplace_back(m-unit(i),r);
    }
    for(int i=0;i<6;i++)if(!sub[i].empty()){
        int j=make_node(move(sub[i]),-1);
        nodes[id].child.emplace_back(i,j);
    }
    if(schedD>=0){assert(d<=schedD);d=schedD;}
    nodes[id].real=d;
    sched[d].push_back(id);return id;
}
int neqs=0;
int bval;
using Dict=unordered_map<K,int>;
Dict square(const Dict& p){
    Dict R;
    for(auto [m,c]:p)if(c)for(auto [n,t]:p)if(t)R[m+n]=plusE(R[m+n],timesE(c,t));
    return R;
}
void read(const char*name,bool goals){
    ifstream in(name);int p,n;in>>p>>n;assert(in&&n&&p==13);
    if(!goals)neqs=n;
    int power[maxD/2+1]={1};for(int j=1;j<=maxD/2;j++)power[j]=timesE(power[j-1],bval);
    for(int i=0;i<n;i++){
        int d,k;in>>d>>k;assert(in&&d<=maxD&&k>0);
        Dict R;
        for(int j=0;j<k;j++){
            K m=0;
            for(int l=0;l<6;l++){
                int x;in>>x;assert(x>=0&&x<100);
                m+=x*unit(l);
            }
            int r,h;in>>h>>r;assert(in&&r>0&&r<13&&h>=0&&h<=maxD/2&&wt(m)+2*h<=d);
            R[m]=plusE(R[m],timesE(power[h],r));
        }
        if(goals){assert(d==19);R=square(square(R));d=104;}
        Poly P;P.reserve(R.size());
        for(auto [m,r]:R)if(r)P.emplace_back(m+(goals?4*unit(4):0),r);
        make_node(move(P),i+(goals?neqs:0),d);
    }
}
template<class F>void each(const Rep&r,F fn){
    if(r.id>=0)fn(r.id,1);
    else for(int j=0;j<int(r.v.size());j++)if(r.v[j])fn(j,int(r.v[j]));
}
struct Cond{int d,typ;K m;int pivot;};
vector<pair<int,V>> seed[maxD+1];
vector<pair<int,V>> tests;
array<vector<const Rep*>,6> actions;
vector<Cond> low,topPath;
int il=0,it=0,gw=104;
int cols=0;
ofstream table;
bool select(const vector<Cond>&a,int k,int d,int typ,K m){
    return k<int(a.size())&&a[k].d==d&&a[k].typ==typ&&a[k].m==m;
}
void dump(V v){
    if(int(v.size())>cols)for(int j=cols;j<int(v.size());j++)assert(!v[j]);
    v.resize(cols);
    table.write((char*)v.data(),cols*2);assert(table);
}
void save(int d,V&&r){
    dump(r);seed[d].emplace_back(il++,move(r));
}
void step(int d){
    for(auto&v:actions)v.resize(labels.size(),nullptr);
    Stage& L=sta[d];
    vector<K> mons;
    for(int i=0;i<6;i++)if(d>=W[i])
        for(K m:sta[d-W[i]].keep)mons.push_back(m+unit(i));
    if(!d)mons.push_back(0);
    sort(mons.begin(),mons.end(),greater<K>());
    mons.erase(unique(mons.begin(),mons.end()),mons.end());
    L.rep.reserve(mons.size()*2);
    int n0=int(labels.size()),n=n0;
    vector<K> fresh;
    auto lift=[&](Acc&x,const Rep&r,int i,int s){
        each(r,[&](int j,int t){
            int c=s==1?t:negE(t);
            const Rep*& slot=actions[i][j];
            if(!slot)slot=&get(labels[j]+unit(i));
            slot->add(x,c);
        });
    };
    for(K m:mons){
        int i=0;
        for(;i<6;i++)if(expi(m,i)&&get(m-unit(i)).id<0)break;
        auto&dst=L.rep[m];
        if(i==6){
            dst.id=n++;fresh.push_back(m);
            labels.push_back(m);
        }else{
            Acc x(n);
            lift(x,get(m-unit(i)),i,1);
            dst.v=x.packed(n);
        }
    }
    vector<V> top(n-n0);

    auto insert=[&](Acc&a,int typ,K m){
        for(int j=n-1;j>=n0;j--)if(int c=valE(a.a[j])){
            assert(c<13);
            if(top[j-n0].empty()){
                assert(select(topPath,it,d,typ,m)&&topPath[it].pivot==j);
                it++;
                top[j-n0]=a.packed(j+1,inv[c]);return;
            }
            a.add(top[j-n0],13-c);
        }
        assert(select(low,il,d,typ,m));
        save(d,a.packed(n0));
    };
    for(int id:sched[d]){
        Node& z=nodes[id];
        Acc a(n);
        a.a[0]=accE(z.val);
        for(auto [i,j]:z.child){
            lift(a,nodes[j].rep,i,1);
            nodes[j].rep=Rep();
        }
        if(z.eq>=0&&z.eq<neqs){if(select(topPath,it,d,z.eq,0)||select(low,il,d,z.eq,0))insert(a,z.eq,0);}
        else z.rep.v=a.packed(n);
    }
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(d>=W[i]+W[j]){
        for(K m:sta[d-W[i]-W[j]].keep){
            if(!select(topPath,it,d,100+i*6+j,m)&&!select(low,il,d,100+i*6+j,m))continue;
            const auto&vi=get(m+unit(i));const auto&vj=get(m+unit(j));
            Acc a(n);
            lift(a,vi,j,1);lift(a,vj,i,-1);
            insert(a,100+i*6+j,m);
        }
    }
    vector<Rep> dst(n-n0);
    labels.resize(n0);
    for(int j=n0;j<n;j++){
        auto&m=dst[j-n0];auto&z=top[j-n0];
        if(z.empty()){
            m.id=int(labels.size());labels.push_back(fresh[j-n0]);L.keep.push_back(fresh[j-n0]);
        }else{
            Acc a(int(labels.size()));
            for(int k=0;k<n0;k++)if(z[k])a.a[k]=accE(negE(z[k]));
            for(int k=n0;k<j;k++)if(z[k])dst[k-n0].add(a,negE(z[k]));
            m.v=a.packed(int(labels.size()));
        }
    }
    int r=int(labels.size());dims.push_back(r);

    auto fix=[&](Rep&t){
        if(t.id>=n0){t=dst[t.id-n0];return;}
        if(t.id>=0||t.v.size()<=size_t(n0))return;
        Acc a(r);
        for(int k=0;k<n0;k++)a.a[k]=accE(t.v[k]);
        for(int k=n0;k<min(n,int(t.v.size()));k++)if(t.v[k])dst[k-n0].add(a,t.v[k]);
        t.v=a.packed(r);
    };
    for(auto&[m,t]:L.rep)fix(t);
    for(int id:sched[d])if(auto&z=nodes[id];z.eq<0||z.eq>=neqs){
        fix(z.rep);
        if(z.eq>=neqs)tests.push_back({z.eq-neqs,move(z.rep.v)});
    }
    for(int i=0;i<6;i++)if(d>=W[i]){
        for(auto&[idx,x]:seed[d-W[i]]){
            if(!select(low,il,d,200+i,idx))continue;
            Acc a(n0);
            for(int k=0;k<int(x.size());k++)if(x[k]){
                const Rep*&val=actions[i][k];
                if(!val)val=&get(labels[k]+unit(i));
                val->add(a,x[k]);
            }
            save(d,a.packed(n0));
        }
    }
    for(int i=0;i<6;i++)if(d==gw+W[i]){
        assert(tests.size()==i+1);
        Acc a(r);
        const auto&x=tests[0].second;
        for(int j=0;j<int(x.size());j++)if(x[j])get(labels[j]+unit(i)).add(a,x[j]);
        tests.push_back({i+1,a.packed(r)});
    }
    if(d>=13)seed[d-13].clear();
    if(d%20==0)cout<<"level "<<d<<" total "<<r<<" kept "<<il<<" sec "<<seconds()<<endl;
}
int main(int argc,char**argv){
    assert(argc==6);
    ifstream p(argv[1]);
    int D,m,n,k;p>>D>>m>>n>>k;assert(p&&D>=162&&D<=180&&m>0&&n>0&&k>0);
    cols=m;
    low.resize(n);topPath.resize(k);
    for(auto v:{&low,&topPath})for(auto&z:*v)p>>z.d>>z.typ>>z.m>>z.pivot;
    vector<K> keys(m);for(auto&x:keys)p>>x;
    assert(p);
    int q=stoi(argv[4]);assert(0<=q&&q<169);
    bval=field(q%13,q/13);
    read(argv[2],false);read(argv[3],true);
    table.open(argv[5],ios::binary);assert(table);
    cout<<"inputs "<<neqs<<" nodes "<<nodes.size()<<endl;
    for(int d=0;d<=D;d++){
        step(d);
        if(seconds()>120||labels.size()>4500)return 3;
    }
    assert(il==n&&it==k&&keys==labels&&tests.size()==7);
    for(auto&[i,v]:tests)dump(v);
    table.close();
    cout<<"done "<<q<<" sec "<<seconds()<<endl;
    return 0;
}
