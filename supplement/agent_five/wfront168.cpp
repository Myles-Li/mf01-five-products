// Adapted from ../rfront168.cpp. Eleven-column weighted module sampled at one b.
// The chosen rows can later be replayed over F13[b]. No division by b.
// Seven key fields component,c,d,f,h,v,u. One thread.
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
using V=vector<uint8_t>;
using Vec=vector<uint16_t>;
constexpr int W[]={3,4,5,6,7,13};
constexpr int inv[]={0,1,7,9,10,8,11,2,5,3,4,6,12};
constexpr K unit(int i){return K(1)<<(7*(5-i));}
inline int expi(K m,int i){return int(m/unit(i)&127);}
constexpr int SW[]={3,4,6,7,10,7,8,10,11,14,0};
constexpr K base(int i){return K(i)<<42;}
inline int comp(K m){return int(m>>42);}
inline int wt(K m){assert(comp(m)<11);int d=SW[comp(m)];for(int i=0;i<6;i++)d+=expi(m,i)*W[i];return d;}
int pad(int n){return (n+15)&~15;}
using Clk=chrono::steady_clock;
auto start=Clk::now();
double seconds(){return chrono::duration<double>(Clk::now()-start).count();}
struct Acc{
    int cnt=0;
    Vec a;
    Acc(int n):a(pad(n)){}
    void prepare(){if(cnt++==440){for(auto&x:a)x%=13;cnt=1;}}
    void add(const V&v,int s){
        if(!s||v.empty())return;
        assert(v.size()<=a.size()&&s>=1&&s<=12&&!(v.size()&15)); prepare();
        auto z=_mm256_set1_epi16(short(s));
        for(int j=0;j<int(v.size());j+=16){
            auto x=_mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i*)(v.data()+j)));
            auto y=_mm256_loadu_si256((const __m256i*)(a.data()+j));
            _mm256_storeu_si256((__m256i*)(a.data()+j),_mm256_add_epi16(y,_mm256_mullo_epi16(x,z)));
        }
    }
    V packed(int n,int s=1)const{
        assert(n<=int(a.size()));
        while(n&&a[n-1]%13==0)n--;
        V x(pad(n));for(int j=0;j<n;j++)x[j]=uint8_t((a[j]%13)*s%13);
        return x;
    }
};
struct Rep{
    int id=-1;
    V v;
    void add(Acc&x,int t)const{
        if(id<0){x.add(v,t);return;}
        assert(id<int(x.a.size()));x.prepare();x.a[id]+=t;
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
    vector<pair<K,int>> val;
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
        d=max(d,wt(m));
        if(m==base(comp(m))){nodes[id].val.emplace_back(m,r);continue;}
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
int neqs=0,weight0[128];
void read(const char*name,bool goals){
    ifstream in(name);int p,n;in>>p>>n;assert(in&&n&&p==13);
    if(!goals)neqs=n;
    for(int i=0;i<n;i++){
        int d,k;in>>d>>k;assert(in&&d<=maxD&&k>0);
        Poly P;P.reserve(k);
        for(int j=0;j<k;j++){
            int col;in>>col;assert(col>=0&&col<11);K m=base(col);
            for(int l=0;l<6;l++){
                int x;in>>x;assert(x>=0&&x<100);
                m+=x*unit(l);
            }
            int r;in>>r;assert(in&&r>0&&r<13&&wt(m)<=d);
            P.emplace_back(m,r);
        }
        if(goals){assert(i<128);weight0[i]=d;}
        make_node(move(P),goals?neqs+i*7:i,d);
    }
}
template<class F>void each(const Rep&r,F fn){
    if(r.id>=0)fn(r.id,1);
    else for(int j=0;j<int(r.v.size());j++)if(r.v[j])fn(j,int(r.v[j]));
}
struct Cond{int d,typ;K m;int pivot;};
vector<V> basis;
vector<Cond> chosen;
vector<pair<int,V>> seed[maxD+1];
vector<pair<int,V>> tests;
long long totalDelta=0;
bool impose(Acc& a,int n,int d,int typ,K m){
    for(int j=n-1;j>=0;j--)if(int x=a.a[j]%13){
        if(basis[j].empty()){
            if(typ<0)return false;
            basis[j]=a.packed(j+1,inv[x]);
            chosen.push_back({d,typ,m,j});
            totalDelta+=d-wt(labels[j]);
            return true;
        }
        a.add(basis[j],13-x);
    }
    return true;
}
void step(int d){
    Stage& L=sta[d];
    vector<K> mons;
    for(int i=0;i<6;i++)if(d>=W[i])
        for(K m:sta[d-W[i]].keep)mons.push_back(m+unit(i));
    for(int i=0;i<11;i++)if(d==SW[i])mons.push_back(base(i));
    sort(mons.begin(),mons.end(),greater<K>());
    mons.erase(unique(mons.begin(),mons.end()),mons.end());
    L.rep.reserve(mons.size()*2);
    int n0=int(labels.size()),n=n0;
    vector<K> fresh;
    auto lift=[&](Acc&x,const Rep&r,int i,int s){
        each(r,[&](int j,int t){
            int c=s==1?t:13-t;
            get(labels[j]+unit(i)).add(x,c);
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
    basis.resize(n);
    auto insert=[&](Acc&a,int typ,K m){
        for(int j=n-1;j>=n0;j--)if(int c=a.a[j]%13){
            if(top[j-n0].empty()){
                top[j-n0]=a.packed(j+1,inv[c]);return;
            }
            a.add(top[j-n0],13-c);
        }
        V v=a.packed(n0);int prev=int(chosen.size());
        impose(a,n0,d,typ,m);
        if(int(chosen.size())>prev)seed[d].emplace_back(prev,move(v));
    };
    for(int id:sched[d]){
        Node& z=nodes[id];
        Acc a(n);
        for(auto [key,val]:z.val)get(key).add(a,val);
        for(auto [i,j]:z.child){
            lift(a,nodes[j].rep,i,1);
            nodes[j].rep=Rep();
        }
        if(z.eq>=0&&z.eq<neqs)insert(a,z.eq,0);
        else z.rep.v=a.packed(n);
    }
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(d>=W[i]+W[j]){
        for(K m:sta[d-W[i]-W[j]].keep){
            const auto&vi=get(m+unit(i));const auto&vj=get(m+unit(j));
            if(vi.id>=0&&vj.id>=0)continue;
            K key=m+unit(i)+unit(j);
            if(vi.id>=0||vj.id>=0){
                // If the reduction above used this particular factor, the
                // comparison of the two products has no new information.
                int k=0;
                for(;k<6;k++)if(expi(key,k)&&get(key-unit(k)).id<0)break;
                if((vi.id<0&&k==j)||(vj.id<0&&k==i))continue;
            }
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
            for(int k=0;k<n0;k++)if(z[k])a.a[k]=13-z[k];
            for(int k=n0;k<j;k++)if(z[k])dst[k-n0].add(a,13-z[k]);
            m.v=a.packed(int(labels.size()));
        }
    }
    int r=int(labels.size());dims.push_back(r);
    basis.resize(r);
    auto fix=[&](Rep&t){
        if(t.id>=n0){t=dst[t.id-n0];return;}
        if(t.id>=0||t.v.size()<=size_t(n0))return;
        Acc a(r);
        for(int k=0;k<n0;k++)a.a[k]=t.v[k];
        for(int k=n0;k<min(n,int(t.v.size()));k++)if(t.v[k])dst[k-n0].add(a,t.v[k]);
        t.v=a.packed(r);
    };
    for(auto&[m,t]:L.rep)fix(t);
    for(int id:sched[d])if(auto&z=nodes[id];z.eq<0||z.eq>=neqs){
        fix(z.rep);
        if(z.eq>=neqs)tests.push_back({z.eq-neqs,move(z.rep.v)});
    }
    int t0=int(tests.size());
    for(int k=0;k<t0;k++){
        int id=tests[k].first;
        if(id%7)continue;
        for(int i=0;i<6;i++)if(weight0[id/7]+W[i]==d){
            Acc a(r);
            for(int j=0;j<int(tests[k].second.size());j++)if(int x=tests[k].second[j])get(labels[j]+unit(i)).add(a,x);
            tests.emplace_back(id+i+1,a.packed(r));
        }
    }
    for(int i=0;i<6;i++)if(d>=W[i]){
        for(auto&[idx,x]:seed[d-W[i]]){
            Acc a(n0);
            for(int k=0;k<int(x.size());k++)if(x[k]){
                auto&val=get(labels[k]+unit(i));
                val.add(a,x[k]);
            }
            V v=a.packed(n0);int prev=int(chosen.size());
            impose(a,n0,d,200+i,idx);
            if(int(chosen.size())>prev)seed[d].emplace_back(prev,move(v));
        }
    }
    if(d>=40){
        static vector<int> first;
        if(first.empty())first.resize(512,-1);
        string state;state.resize(512,' ');
        bool new_target=false;
        for(auto&[i,v]:tests){
            if(first.at(i)<0){
                Acc a(r);a.add(v,1);
                if(impose(a,r,d,-1,0)){first[i]=d;new_target=true;}
            }
            state[i]=first[i]>=0?'.':'x';
        }
        if(new_target||d%4==0){
            while(!state.empty()&&state.back()==' ')state.pop_back();
        cout<<d<<" dim "<<r<<" free "<<r-chosen.size()<<" rank "<<chosen.size()<<" degree "<<totalDelta/2;
            for(int i=0;i<int(state.size());i+=7)cout<<" "<<i/7<<":"<<state.substr(i,7);
            cout<<" sec "<<seconds()<<endl;
        }
    }
    if(d>=13)seed[d-13].clear();
}
int main(int argc,char**argv){
    assert(argc==4);
    int D=stoi(argv[3]);assert(D<=maxD);
    read(argv[1],false);read(argv[2],true);
    cout<<"inputs "<<neqs<<" nodes "<<nodes.size()<<endl;
    for(int d=0;d<=D;d++){
        step(d);
        if(seconds()>65||labels.size()>3100)return 3;
    }
    return 0;
}


