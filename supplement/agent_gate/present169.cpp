// Two-parameter high-order presentation over F13[p,q] with p set to 1.
// Relative monomials in z,d,H are represented by a list of q-blocks.
#include <cassert>
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <string>
#include <unordered_map>
#include <chrono>
#include <immintrin.h>
#include <cstring>
#include <cstdio>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using Byte=unsigned char;
using Word=unsigned short;
using Clock=chrono::steady_clock;
const int W[9]={0,3,6,9,12,15,18,6,12};
const int inv[13]={0,1,7,9,10,8,11,2,5,3,4,6,12};
const string dir="agent_gate/";
const int MAX=190;
int key(int i,int z,int d,int h){assert(i>=0&&i<9&&z>=0&&z<128&&d>=0&&d<64&&h>=0&&h<32);return i+16*(z+128*(d+64*h));}
int wt(int v){return W[v%16]+7*(v/16%128)+4*(v/2048%64)+5*(v/131072);}
vector<int> mons(int i,int n){
    vector<int> r;
    for(int h=0;5*h<=n;h++)for(int d=0;5*h+4*d<=n;d++)if((n-5*h-4*d)%7==0)r.push_back(key(i,(n-5*h-4*d)/7,d,h));
    return r;
}
struct Term {int m,k,a;};
struct Equation {int w; vector<Term> top,lo;};
struct Source {int i,s;};
int dim[MAX]={},size0[MAX]={};
int width(int n){return n<0?0:(dim[n]+15)&~15;}
struct V {
    int w=-1,unit=-1;
    vector<Byte> val;
    void reset(int d){w=d;unit=-1;val.resize(size0[d]);}
};
inline void ax(Word *p, const Byte*x, int n,int v){
    assert((n&15)==0);
    auto m=_mm256_set1_epi16(short(v));
    for(int i=0;i<n;i+=16){
        auto a=_mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i*)(x+i)));
        auto b=_mm256_loadu_si256((const __m256i*)(p+i));
        auto c=_mm256_add_epi16(b,_mm256_mullo_epi16(a,m));
        _mm256_storeu_si256((__m256i*)(p+i),c);
    }
}
struct Acc {
    vector<Word> a; int w,cnt=0;
    Acc(int n):a(size0[n]),w(n){}
    void norm(){for(auto&x:a)x%=13;cnt=0;}
    void add(const V&v,int k,int x){
        if(++cnt>=440){norm();cnt=1;}
        assert(v.w>=0&&v.w+2*k<=w&&x>0&&x<13);
        Word *p=a.data()+size0[w]-size0[w-2*k];
        if(v.unit>=0){p[v.unit]+=Word(x);return;}
        if(v.w==w-2*k){ax(p,v.val.data(),size0[v.w],x);return;}
        const Byte*src=v.val.data();
        for(int s=v.w,t=w-2*k;s>=0;s-=2,t-=2){
            int n=width(s);ax(p,src,n,x);src+=n;p+=width(t);
        }
    }
    void write(V&v,int x=1){
        v.reset(w);
        for(int j=0;j<int(a.size());j++)v.val[j]=Byte((a[j]%13)*x%13);
    }
};
struct Pivot {
    bool exists=false;
    Source src;
    vector<Byte> coeff,aug;
    V tail;
};
struct Level{
    int d;
    vector<int>M;
    vector<Source> rows,dep;
    unordered_map<int,int> pos;
    vector<Pivot> piv;
};
template<class T>void put(FILE*f,T a){assert(fwrite(&a,sizeof(T),1,f)==1);}
template<class T>void put(FILE*f,const vector<T>&a){put(f,int(a.size()));if(!a.empty())assert(fwrite(a.data(),sizeof(T),a.size(),f)==a.size());}
void put(FILE*f,const V&v){put(f,v.w);put(f,v.unit);put(f,v.val);}
struct Plan{
    vector<Equation> eq;
    vector<Level> levels;
    vector<int> free;
    unordered_map<int,V> rep;
    int top;
    Plan(int up):top(up),levels(up+1){
        ifstream in(dir+"relative169.txt");int k,r,n;in>>k>>r;assert(in&&k==9&&r==27);
        for(int i=0;i<k;i++){in>>n;assert(n==W[i]);}
        eq.resize(r);
        for(auto&e:eq){
            in>>e.w>>n;assert(in&&n>0);
            while(n--){
                int i,z,d,h,l,a;in>>i>>z>>d>>h>>l>>a;
                int m=key(i,z,d,h);
                assert(in&&l>=0&&a>0&&a<13&&wt(m)+2*l<=e.w);
                (wt(m)==e.w?e.top:e.lo).push_back({m,l,a});
            }
        }
        for(int d=0;d<=top;++d)prepare(d);
    }
    vector<int> row( Level&L,Source s)const{
        vector<int> z(L.M.size());
        for(auto t:eq[s.i].top)z[L.pos.at(t.m+s.s)]=t.a;
        return z;
    }
    void prepare(int d){
        auto&L=levels[d];L.d=d;
        for(int i=0;i<9;i++)for(auto t:mons(i,d-W[i]))L.M.push_back(t);
        sort(L.M.rbegin(),L.M.rend(),[](int x,int y){return ((x/16%128)*131072+(x/131072)*1024+(x/2048%64)*16+x%16)<((y/16%128)*131072+(y/131072)*1024+(y/2048%64)*16+y%16);});
        int m=int(L.M.size());L.piv.resize(m);
        for(int i=0;i<m;++i)L.pos.emplace(L.M[i],i);
        // Prefer the lowest-degree generators when multiple choices are available.
        for(int i=0;i<int(eq.size());i++)for(int t:mons(0,d-eq[i].w))L.rows.push_back({i,t});
        stable_sort(L.rows.begin(),L.rows.end(),[&](Source x,Source y){return eq[x.i].w<eq[y.i].w;});
        for(auto s:L.rows){
            vector<int>z=row(L,s);vector<Byte>cf(m);bool dep=true;
            for(int j=0;j<m;++j)if(int a=z[j]%13){
                auto&p=L.piv[j];
                if(p.exists){
                    cf[j]=Byte(13-a);
                    for(int i=j+1;i<m;++i)z[i]+=(13-a)*p.coeff[i];
                }else{
                    p.exists=true;p.src=s;p.aug.swap(cf);p.aug[j]=Byte(inv[a]);p.coeff.resize(m);
                    for(int i=j;i<m;++i)p.coeff[i]=Byte((z[i]%13)*inv[a]%13);
                    dep=false;break;
                }
            }
            if(dep)L.dep.push_back(s);
        }
        for(int j=0;j<m;++j)if(!L.piv[j].exists){
            auto&b=rep[L.M[j]];b.w=d;b.unit=int(free.size());free.push_back(L.M[j]);
        }
        dim[d]=int(free.size());
        if(d>=52){cout<<"wt "<<d<<" left";for(int x:free)if(wt(x)==d)cout<<" "<<x%16<<","<<x/16%128<<","<<x/2048%64<<","<<x/131072;cout<<endl;}
        size0[d]=width(d)+(d<2?0:size0[d-2]);
    }
    void source(Acc&v,Source s){
        for(auto&t:eq[s.i].lo)v.add(rep.at(t.m+s.s),t.k,t.a);
    }
    void lift(int d,FILE*out){
        auto&L=levels[d];int m=int(L.M.size());
        for(int j=0;j<m;++j){
            auto&p=L.piv[j];if(!p.exists)continue;
            Acc v(d);source(v,p.src);
            for(int i=0;i<j;++i)if(p.aug[i]){
                assert(L.piv[i].exists);v.add(L.piv[i].tail,0,p.aug[i]);
            }
            v.write(p.tail,p.aug[j]);
        }
        for(int j=m-1;j>=0;j--){
            auto&p=L.piv[j];if(!p.exists)continue;
            Acc v(d);v.add(p.tail,0,12);
            for(int i=j+1;i<m;++i)if(int a=p.coeff[i])v.add(rep.at(L.M[i]),0,13-a);
            v.write(rep[L.M[j]]);
        }
        int n=0;
        if(d>=25&&d<=68)for(auto s:L.dep){
            Acc v(d);source(v,s);
            for(auto&t:eq[s.i].top)v.add(rep.at(t.m+s.s),0,t.a);
            v.norm();
            if(any_of(v.a.begin(),v.a.end(),[](Word a){return a!=0;})){
                V r;v.write(r);put(out,r);n++;
            }
        }
        int old=d>0?dim[d-1]:0;
        cout<<"d "<<d<<" y "<<dim[d]-old<<" total "<<dim[d]<<" mon "<<m<<" dep "<<L.dep.size()<<" use "<<n;
        for(auto &p:L.piv)vector<Byte>().swap(p.tail.val);
    }
    void save(FILE*out){
        put(out,-1);put(out,free);
        for(int v:{16,2048,131072}){
            for(int k:free)if(wt(k+v)<=top)put(out,rep.at(k+v));
        }
        for(int i=0;i<9;++i)put(out,rep.at(i));
    }
};
int main(int argc,char**argv){
    assert(argc==2);int top=stoi(argv[1]);assert(top>=45&&top<100);
    auto start=Clock::now();Plan P(top);
    auto out=fopen((dir+"relations169.bin").c_str(),"wb");assert(out);
    put(out,top);
    for(int d=0;d<=top;++d){
        P.lift(d,out);
        cout<<" sec "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    }
    if(top>=82){
        ifstream det(dir+"det169.txt");
        int w,n;det>>w>>n;
        assert(det&&w==82&&n>0);
        Acc s(w);
        while(n--){
            int i,z,d,h,k,x;det>>i>>z>>d>>h>>k>>x;
            int id=key(i,z,d,h);
            assert(det&&wt(id)+2*k<=w&&k>=0);
            s.add(P.rep.at(id),k,x);
        }
        V v;s.write(v);put(out,v);
    }
    P.save(out);assert(fclose(out)==0);return 0;
}
