#define main present_entry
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
const string dir="agent_cross/q4_170/";
const int MAX=128;
int key(int i,int z,int d,int h){assert(i>=0&&i<9&&z>=0&&z<128&&d>=0&&d<32&&h>=0&&h<32);return i+16*(z+128*(d+32*h));}
int wt(int v){return W[v%16]+v/16%128+4*(v/2048%32)+5*(v/65536);}
vector<int> mons(int i,int n){
    vector<int> r;
    for(int h=0;5*h<=n;h++)for(int d=0;5*h+4*d<=n;d++)r.push_back(key(i,n-5*h-4*d,d,h));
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
        for(int s=v.w,t=w-2*k;s>=0;s=-1){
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
        ifstream in(dir+"relative.txt");int k,r,n;in>>k>>r;assert(in&&k==9&&r==36);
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
        for(auto&e:eq){
            unordered_map<int,int> v;
            for(auto t:e.lo){
                for(int j=0;j<t.k;++j)t.a=t.a*6%13;
                v[t.m]+=t.a;
            }
            e.lo.clear();
            for(auto kv:v)if(kv.second%13)e.lo.push_back({kv.first,0,kv.second%13});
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
        sort(L.M.rbegin(),L.M.rend());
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
        size0[d]=width(d);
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
        if(d>=45)for(auto s:L.dep){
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
        for(int v:{16,2048,65536}){
            for(int k:free)if(wt(k+v)<=top)put(out,rep.at(k+v));
        }
        for(int i=0;i<9;++i)put(out,rep.at(i));
    }
};
int main(int argc,char**argv){
    assert(argc==2);int top=stoi(argv[1]);assert(top>=45&&top<100);
    auto start=Clock::now();Plan P(top);
    auto out=fopen((dir+"preview.bin").c_str(),"wb");assert(out);
    put(out,top);
    for(int d=0;d<=top;++d){
        P.lift(d,out);
        cout<<" sec "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    }
    P.save(out);assert(fclose(out)==0);return 0;
}

#undef main
template<class T> T get(FILE*f){T x;assert(fread(&x,sizeof(T),1,f)==1);return x;}
template<class T>vector<T>getv(FILE*f){
    int n=get<int>(f);assert(n>=0&&n<10000000);vector<T>v(n);
    if(n)assert(fread(v.data(),sizeof(T),n,f)==n);return v;
}
V getrep(FILE*f,int w){
    V t;t.w=w;t.unit=get<int>(f);t.val=getv<Byte>(f);return t;
}
struct Sparse {
    int unit=-1;
    vector<Byte>v;
};
int N;
Sparse eval(const V&x,int q){
    Sparse p;p.unit=x.unit;if(x.unit>=0)return p;
    assert(x.val.size()==size0[x.w]);
    p.v.resize(N);
    int s=0,c=1;
    for(int d=x.w;d>=0;d-=2){
        if(!c)break;
        for(int j=0;j<dim[d];j++)p.v[j]=Byte((p.v[j]+c*x.val[s+j])%13);
        break;
    }
    return p;
}
using Mat=vector<Sparse>;
struct Oper {
    Mat B;
    vector<Byte> apply(const vector<Byte>&x)const{
        assert(int(x.size())==N);
        vector<Word>a(N);int ct=0;
        for(int i=0;i<N;i++)if(x[i]){
            if(++ct>=440){for(auto&y:a)y%=13;ct=1;}
            auto &v=B.at(i);if(v.unit>=0)a[v.unit]+=x[i];
            else{assert(v.v.size()==N);ax(a.data(),v.v.data(),N,x[i]);}
        }
        vector<Byte> y(N);for(int i=0;i<N;i++)y[i]=Byte(a[i]%13);return y;
    }
    vector<Byte> apply(int i)const{
        auto &v=B.at(i);if(v.unit<0){assert(v.v.size()==N);return v.v;}
        vector<Byte>a(N);a[v.unit]=1;return a;
    }
};
struct Evalmat {
    Oper ops[3];
    int top,D;
    vector<int> basis;
    unordered_map<int,int> pos;
    vector<vector<Byte>> rows[MAX];
    vector<int> rowidx[MAX];
    Evalmat(int q,int up):D(up){
        auto f=fopen((dir+"preview.bin").c_str(),"rb");assert(f);
        top=get<int>(f);vector<V> data;
        for(;;){int d=get<int>(f);if(d<0)break;data.push_back(getrep(f,d));}
        basis=getv<int>(f);
        for(int d=0;d<=D;++d){
            if(d>top){
                for(int i=dim[d-5];i<dim[d-4];++i)basis.push_back(basis[i]+2048);
            }
            for(int m:basis)if(wt(m)<=d)dim[d]++;
            size0[d]=width(d);
        }
        for(int i=0;i<dim[D];i++)assert(pos.emplace(basis[i],i).second);
        N=width(D);
        int X[3]={16,2048,65536};
        for(int j=0;j<3;++j){
            int w=wt(X[j]);
            auto&B=ops[j].B;B.resize(N);
            for(int i=0;i<dim[top-w];i++){
                int d=get<int>(f);assert(d==w+wt(basis[i]));
                B[i]=eval(getrep(f,d),q);
            }
        }
        for(int i=0;i<9;++i){
            int d=get<int>(f);auto v=getrep(f,d);assert(v.unit==pos.at(i));
        }
        assert(fgetc(f)==EOF);fclose(f);
        // New d-multiples beyond the truncation are always kept explicitly.
        for(int i=dim[top-4];i<dim[D-4];++i)ops[1].B[i].unit=pos.at(basis[i]+2048);
        for(int j:{0,2}){
            auto&B=ops[j].B;int w=wt(X[j]);
            for(int i=dim[top-w];i<dim[D-w];++i){
                int k=pos.at(basis[i]-2048);
                if(B[k].unit>=0&&ops[1].B[B[k].unit].unit>=0)
                    B[i].unit=ops[1].B[B[k].unit].unit;
                else B[i].v=ops[1].apply(ops[j].apply(k));
            }
        }
        for(int i=0;i<int(data.size());++i){
            auto&r=data[i];auto z=eval(r,q);
            assert(z.unit<0);
            rows[r.w].push_back(move(z.v));rowidx[r.w].push_back(i);
        }
    }
};
struct Rref {
    int rank=0,det=1;vector<int> cols;
    vector<vector<Byte>>p;
    Rref():p(N){}
    bool add(const vector<Byte>&v){
        vector<Word>a(v.begin(),v.end());int ct=0;
        for(int j=int(v.size())-1;j>=0;j--)if(int b=a[j]%13){
            if(p[j].empty()){
                p[j].resize((j+16)&~15);
                for(int i=0;i<=j;++i)p[j][i]=Byte((a[i]%13)*inv[b]%13);
                rank++;det=det*b%13;cols.push_back(j);return true;
            }
            if(++ct>=440){for(int i=0;i<=j;++i)a[i]%=13;ct=1;}
            ax(a.data(),p[j].data(),int(p[j].size()),13-b);
        }
        return false;
    }
};
#ifndef Q_ONLY
int main(int argc,char**argv){
    assert(argc==4);
    assert(present_entry(2,argv)==0);fill_n(dim,MAX,0);fill_n(size0,MAX,0);int q=stoi(argv[1]),D=stoi(argv[2]),mode=stoi(argv[3]);assert(D>=54&&D<110);
    auto t0=Clock::now();
    Evalmat A(q,D);Rref P;
    vector<vector<Byte>> rows;
    int roww=0;vector<int> idx[MAX];
    auto fout=fopen((dir+"preview_"+to_string(q)+".txt").c_str(),"w");assert(fout);
    for(int d=45;d<=D;++d){
        auto accept=[&](vector<Byte>&v,int j,int i){
            if(P.add(v)){
                for(int k=dim[d];k<N;k++)assert(!v[k]);
                fprintf(fout,"%d %d %d %d\n",d,j,i,P.cols.back());roww+=d;
                idx[d].push_back(int(rows.size()));rows.push_back(move(v));
            }
        };
        for(int i=0;i<int(A.rows[d].size());i++)accept(A.rows[d][i],-1,A.rowidx[d][i]);
        for(int j=0;j<3;++j)if(mode&(1<<j)){
            int w=j==0?1:j==1?4:5;
            for(int i:idx[d-w]){
                auto v=A.ops[j].apply(rows[i]);accept(v,j,i);
            }
        }
        cout<<"d "<<d<<" added "<<idx[d].size()<<" rank "<<P.rank<<" dim "<<dim[d]<<" res "<<dim[d]-P.rank<<" time "<<chrono::duration<double>(Clock::now()-t0).count()<<endl;
    }
    assert(fclose(fout)==0);
    int colw=0;for(int j:P.cols)colw+=wt(A.basis[j]);
    cout<<"minor "<<P.rank<<" det "<<P.det<<" rows "<<roww<<" columns "<<colw<<" degree bound "<<(roww-colw)/2<<endl;
    return 0;
}

#endif

