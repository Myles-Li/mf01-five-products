// Relative weighted bottom-up elimination for the parallel chart.  C++17.
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <fstream>
#include <string>
#include <unordered_map>
#include <immintrin.h>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using Byte=uint8_t;
using Word=uint16_t;
using Key=uint64_t;
using Clock=chrono::steady_clock;
using Vec=vector<Byte>;
const int W[6]={3,4,5,6,7,13};
const int inv[13]={0,1,7,9,10,8,11,2,5,3,4,6,12};
constexpr Key unit(int i){return Key(1)<<((5-i)*7);}
int wt(Key k){int w=0;for(int i=0;i<6;i++)w+=int((k/unit(i))&127)*W[i];return w;}
void mon(vector<Key>&a,int w,int i=0,Key m=0){
    if(i==6){if(!w)a.push_back(m);return;}
    for(int j=w/W[i];j>=0;j--)mon(a,w-j*W[i],i+1,m+j*unit(i));
}
struct Term{Key m;int k,v;};
struct Eq{int w;vector<Term> top,low;};
vector<Eq> load(const char*file,int b){
    ifstream in(file);
    int t;in>>t;assert(in&&t>0);
    vector<Eq> out(t);
    for(auto&r:out){
        int n;in>>r.w>>n;assert(in&&r.w>0&&n>0);
        unordered_map<Key,int> bucket;
        for(int i=0;i<n;i++){
            Key m=0;
            for(int j=0;j<6;j++){
                int f;in>>f;assert(0<=f&&f<128);m+=f*unit(j);
            }
            int k,a;in>>k>>a;
            assert(in&&k>=0&&wt(m)+2*k<=r.w&&a>0&&a<13);
            if(wt(m)==r.w)r.top.push_back({m,k,a});
            else if(b<0)r.low.push_back({m,k,a});
            else{
                for(int j=0;j<k;j++)a=a*b%13;
                bucket[m]=(bucket[m]+a)%13;
            }
        }
        for(auto [m,a]:bucket)if(a)r.low.push_back({m,0,a});
    }
    return out;
}
inline int pad(int n){return (n+15)&~15;}
inline void axpy(Word*dst,const Byte*src,int n,int a){
    assert(a>0&&a<13&&(n&15)==0);
    const auto A=_mm256_set1_epi16(short(a));
    for(int i=0;i<n;i+=16){
        auto x=_mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i*)(src+i)));
        auto y=_mm256_loadu_si256((const __m256i*)(dst+i));
        _mm256_storeu_si256((__m256i*)(dst+i),_mm256_add_epi16(y,_mm256_mullo_epi16(x,A)));
    }
}
struct Dense{
    int w=-1,col=-1;
    Vec x;
    void mono(int d,int i){w=d;col=i;}
};
struct Acc{
    int count=0;
    vector<Word> x;
    explicit Acc(int n):x(pad(n)){}
    void safe(){if(count++>=440){for(auto&v:x)v%=13;count=1;}}
    void add(const Vec&v,int k){
        if(!k||v.empty())return;
        safe();assert(v.size()<=x.size());axpy(x.data(),v.data(),int(v.size()),k);
    }
    void write(Vec&v,int k=1)const{
        v.resize(x.size());
        for(int j=0;j<int(x.size());j++)v[j]=Byte((x[j]%13)*k%13);
    }
};
struct Pivot{
    int eq=-1;
    Key multiplier=0;
    Vec lead;
    Dense tail;
};
struct Source{int w,eq;Key multiplier;};
struct Elim{
    int rank=0;
    vector<Vec> piv;
    vector<Source> chosen;
    vector<int> cols;
    bool impose(Acc&v,bool save=true){
        for(int i=int(piv.size())-1;i>=0;--i)if(int a=v.x[i]%13){
            if(piv[i].empty()){
                if(!save)return true;
                v.x.resize(pad(i+1));
                for(int j=i+1;j<pad(i+1);j++)v.x[j]=0;
                v.write(piv[i],inv[a]);rank++;cols.push_back(i);
                return true;
            }
            v.add(piv[i],13-a);
        }
        return false;
    }
};
struct Plan{
    int B,D;
    vector<Eq> eq,goals;
    vector<vector<Key>> mons;
    vector<int> dim,siz;
    vector<Key> keep;
    unordered_map<Key,Dense> nf;
    Elim E;
    long long mem=0;
    Plan(int b,int d):B(b),D(d),eq(load("input.dat",B)),goals(load("gamma.dat",B)),mons(d+1),dim(d+1),siz(d+1){
        for(int j=0;j<=D;j++)mon(mons[j],j);
        nf.reserve(40000);
    }
    int first=0,last=1000000;
    int count(int d)const{return max(0,min(last,dim[d])-first);}
    void add(Acc&out,int d,const Dense&v,int k,int a){
        if(!a)return;
        assert(v.w>=0&&d>=v.w+2*k&&a>0&&a<13);
        out.safe();
        int t=d-2*k,m=v.w,pos=siz[d]-siz[t];
        if(v.col>=0){
            if(v.col<first||v.col>=last)return;
            assert(v.col<dim[t]&&pos+v.col-first<int(out.x.size()));
            out.x[pos+v.col-first]+=a;
            return;
        }
        if(v.x.empty())return;
        if(d-2*k==m||B>=0){
            assert(size_t(pos)+v.x.size()<=out.x.size());
            axpy(out.x.data()+pos,v.x.data(),int(v.x.size()),a);
            return;
        }
        int j=0;
        for(;m>=0;t-=2,m-=2){
            int w=pad(count(m));
            if(!w)break;
            assert(pos+w<=int(out.x.size())&&j+w<=int(v.x.size()));
            axpy(out.x.data()+pos,v.x.data()+j,w,a);
            j+=w;
            pos+=pad(count(t));
        }
        assert(j==int(v.x.size()));
    }

    struct Row{ int i;Key m;int pivot=-1,mul=1;bool extra=false;vector<pair<int,int>>ops; };
    Dense target(const Eq&g, Key m){
        Dense v;v.w=g.w+wt(m);assert(v.w<=D);Acc a(siz[v.w]);
        for(auto*t:{&g.top,&g.low})for(auto s:*t)add(a,v.w,nf.at(m+s.m),s.k,s.v);
        a.write(v.x);return v;
    }
    vector<Source>path; int next=0; vector<int>cols;ofstream binary,extra;
    template<class T>void put(const T&t){binary.write((const char*)&t,sizeof(t));assert(binary);}
    void dump(int d,const Vec&row){put(d);int size=int(row.size());assert(size==siz[d]);put(size);binary.write((const char*)row.data(),size);assert(binary);}
    void solve(int d){
        const auto&M=mons[d];int n=int(M.size());unordered_map<Key,int>ix;
        for(int j=0;j<n;j++)ix.emplace(M[j],j);
        vector<Pivot>piv(n);vector<Row>work;bool symbolic=B<0;
        for(int i=0;i<int(eq.size());i++){
            const auto&r=eq[i];if(r.w>d)continue;
            for(auto t:mons[d-r.w]){
                Row z{i,t};Acc a(n);
                for(auto s:r.top){int j=ix.at(s.m+t);assert(!a.x[j]);a.x[j]=s.v;}
                for(int j=0;j<n;j++)if(int c=a.x[j]%13){
                    if(piv[j].eq<0){
                        piv[j].eq=i;piv[j].multiplier=t;a.write(piv[j].lead,inv[c]);z.pivot=j;z.mul=inv[c];break;
                    }
                    z.ops.push_back({j,13-c});a.add(piv[j].lead,13-c);
                }
                if(z.pivot<0&&symbolic){
                    if(next<int(path.size())&&path[next].w==d&&path[next].eq==i&&path[next].multiplier==t)next++;
#ifdef DISCOVER
                    else if(d>=77&&(i==6||i==22||i==13||i==9||i==5))z.extra=true;
#else
                    else if(d==77&&i==6&&t==Key(171800789121))z.extra=true;
#endif
                    else continue;
                }
                work.push_back(move(z));
            }
        }
        for(int i=0;i<n;i++)if(piv[i].eq<0){nf[M[i]].mono(d,int(keep.size()));keep.push_back(M[i]);}
        dim[d]=int(keep.size());siz[d]=pad(count(d))+(symbolic&&d>=2?siz[d-2]:0);
        E.piv.resize(dim[d]);
        for(const auto&z:work){
            Acc out(siz[d]);
            for(auto s:eq[z.i].low)add(out,d,nf.at(s.m+z.m),s.k,s.v);
            for(auto[k,c]:z.ops){const auto&r=piv[k].tail;assert(r.w==d);out.add(r.x,c);}
            if(z.pivot>=0){auto&r=piv[z.pivot].tail;r.w=d;out.write(r.x,z.mul);}
            else if(!symbolic){if(E.impose(out))E.chosen.push_back({d,z.i,z.m});}
            else{Vec raw;out.write(raw);if(z.extra){swap(extra,binary);put(z.i);put(z.m);}dump(d,raw);if(z.extra)swap(extra,binary);}
        }
        if(symbolic&&d==D)return;
        for(int j=n-1;j>=0;j--)if(piv[j].eq>=0){
            auto&z=piv[j];Acc out(siz[d]);out.add(z.tail.x,12);
            for(int k=j+1;k<n;k++)if(int c=z.lead[k])add(out,d,nf.at(M[k]),0,13-c);
            auto&r=nf[M[j]];r.w=d;out.write(r.x);mem+=r.x.size();
        }
        if(symbolic)assert(next==int(path.size())||path[next].w>d);
    }
    void preview(int d){
        for(int i=0;i<int(goals.size());i++){
            string q;
            for(int j=-1;j<6;j++){
                if(goals[i].w+(j<0?0:W[j])>d)continue;
                Dense v=target(goals[i],j<0?Key(0):unit(j));
                Acc a(siz[d]);add(a,d,v,0,1);q+=E.impose(a,false)?'x':'.';
            }
            if(!q.empty())cout<<" "<<i<<":"<<q;
        }
    }
    void save(){
        ofstream f("path.txt");assert(f);
        f<<D<<" "<<B<<" "<<keep.size()<<" "<<E.rank<<"\n";
        long long rowsum=0,colsum=0;
        for(int i=0;i<E.rank;i++){auto z=E.chosen[i];int k=E.cols[i];rowsum+=z.w;colsum+=wt(keep[k]);f<<z.w<<" "<<z.eq<<" "<<z.multiplier<<" "<<k<<"\n";}
        cout<<"degrees "<<rowsum<<" "<<colsum<<" bound "<<(rowsum-colsum)/2<<endl;
    }
    void reload(){
        ifstream f("path.txt");int d,b,n,rank;
        f>>d>>b>>n>>rank;assert(f&&D==d&&rank>0);
        for(int i=0;i<rank;i++){int k;Source s;f>>s.w>>s.eq>>s.multiplier>>k;assert(f&&k>=0&&k<n);path.push_back(s);cols.push_back(k);}
        extra.open("extra"+to_string(first)+".bin",ios::binary);
        binary.open("mat"+to_string(first)+".bin",ios::binary);put(D);put(b);put(n);put(rank);put(first);put(last);for(auto c:cols)put(c);
    }
    void done(int i){
        assert(next==int(path.size())&&i>=0&&i<int(goals.size()));
        assert(goals[i].w+13<D);
        for(int j=0;j<=D;j++)put(dim[j]);for(auto k:keep)put(k);put(i);
        for(int j=-1;j<6;j++){Dense v=target(goals[i],j<0?Key(0):unit(j));dump(v.w,v.x);}
        binary.close();extra.close();
    }
};
int main(int argc,char**argv){
    assert(argc==4||argc==6);int b=stoi(argv[1]),D=stoi(argv[2]),i=stoi(argv[3]);const auto start=Clock::now();Plan p(b,D);
    if(argc==6){assert(b<0);p.first=stoi(argv[4]);p.last=stoi(argv[5]);}
    if(b<0)p.reload();
    for(int d=0;d<=D;d++){
        p.solve(d);
        if(d>=42 && (d%2==0||d==D)){
            cout<<d<<" dim "<<p.dim[d];
            if(b>=0){cout<<" free "<<p.dim[d]-p.E.rank;p.preview(d);}
            cout<<" MiB "<<p.mem/1048576<<" sec "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
    }
    if(b>=0){
        if(i>=0)p.save();
        else{
            Dense t=p.target(p.goals[-i-1],Key(0));
            Acc a(p.siz[D]);p.add(a,D,t,0,1);
            bool outside=p.E.impose(a,false);
            cout<<"special "<<b<<" target "<<-i-1<<" zero "<<int(!outside)<<endl;
            return int(outside);
        }
    }else p.done(i);
    return 0;
}

