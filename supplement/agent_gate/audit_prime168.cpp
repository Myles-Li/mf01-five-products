// Independent prime fibres, b=0..12. No parent matrix code is included.
// Reverse Horner evaluation. Leftmost pivots. Reduce modulo 13 after each addition.
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <immintrin.h>
#include <chrono>
#ifdef NDEBUG
#error Use an assertion-enabled compiler
#endif
#define NOMINMAX
#include <windows.h>
using namespace std;
using Y=uint8_t;
constexpr int N=1995,M=3026,T=7,D=166,S=((M+31)/32)*32;
using Row=array<Y,S>;
__m256i table13[13];
Y inv13[13];
// For self assignment either argument may alias out.
inline void update(Row& out,const Row& x,int k,const Row& y,int lo=0,int hi=S){
    assert(k>=0&&k<13);
    auto q=table13[k],p=_mm256_set1_epi8(13);
    for(int j=lo-(lo%32);j<hi;j+=32){
        auto a=_mm256_loadu_si256((const __m256i*)(x.data()+j));
        auto b=_mm256_loadu_si256((const __m256i*)(y.data()+j));
        auto w=_mm256_add_epi8(_mm256_shuffle_epi8(q,a),b);
        w=_mm256_min_epu8(w,_mm256_sub_epi8(w,p));
        _mm256_storeu_si256((__m256i*)(out.data()+j),w);
    }
}
void prepare(){
    for(int k=0;k<13;k++){
        Row v{};
        for(int j=0;j<32;j++) v[j]=Y(k*(j%16)%13);
        table13[k]=_mm256_loadu_si256((__m256i*)v.data());
        for(int i=1;i<13;i++)if(i*k%13==1)inv13[k]=Y(i);
        if(k)assert((k*inv13[k])%13==1);
        Row x{},y{},z{};
        for(int j=0;j<S;j++){x[j]=Y(j%13);y[j]=Y((j/13)%13);}
        update(z,x,k,y);
        for(int j=0;j<S;j++)assert(z[j]==(k*x[j]+y[j])%13);
    }
}

struct Fibre{
    vector<int> pos=vector<int>(M,-1);
    vector<Row> base;
    array<Row,T> goals{};
    Fibre(){base.reserve(N);}
    void put(Row&z,int i){
        for(int j=0;j<M;j++)if(z[j]){
            if(pos[j]<0){
                if(i>=N)continue;
                pos[j]=int(base.size());
                base.push_back(z);
                return;
            }
            const Row&r=base[pos[j]];
            int k=((13-z[j])*inv13[r[j]])%13;
            update(z,r,k,z,j);
            assert(z[j]==0);
        }
        if(i>=N)goals[i-N]=z;
    }
    void emit(int b)const{
        cout<<b<<" "<<base.size();
        bool zero=all_of(goals[0].begin(),goals[0].end(),[](int z){return z==0;});
        if(zero){cout<<" excluded\n";return;}
        cout<<" candidates";
        for(int i=1;i<T;i++){
            int r=-1;
            for(int k=0;k<13;k++){
                bool ok=true;
                for(int j=0;j<S;j++)if(goals[0][j]*k%13!=goals[i][j]){ok=false;break;}
                if(ok){assert(r<0);r=k;}
            }
            cout<<" "<<r;
        }
        cout<<"\n";
    }
};
int main(int argc,char**argv){
    assert(SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS));
    auto t=chrono::steady_clock::now();
    prepare();
    assert(argc==3);
    ifstream meta(argv[1]);int n,m,tg,b0,d=0,j;
    meta>>n>>m>>tg>>b0>>d;
    assert(meta&&n==N&&m==M&&tg==T&&b0==2&&d==D);
    vector<int> seen(m);
    for(int i=0;i<n;i++){meta>>j;assert(meta&&j>=0&&j<m&&!seen[j]);seen[j]=1;}
    vector<int> cw(m),rw(n+tg);
    for(int&x:cw){meta>>x;assert(meta&&x>=0&&x<=d);}
    for(int&x:rw){meta>>x;assert(meta&&x>=0&&x<=d);}

    assert(is_sorted(cw.begin(),cw.end())&&!(meta>>j));
    const int tt[]={0,3,4,5,6,7,13};for(int i=0;i<7;i++)assert(rw[n+i]==104+tt[i]);
    ifstream bin(argv[2],ios::binary);
    vector<Fibre> f(13);
    vector<Row> coeff(84);
    vector<int> len(84);
    int bytes=0;
    for(int i=0;i<n+tg;i++){
        int end=rw[i]/2;
        for(int k=0;k<=end;k++){
            int a=0;
            while(a<m&&cw[a]+2*k<=rw[i])a++;
            len[k]=a;bytes+=a;
            coeff[k].fill(0);
            if(a){bin.read((char*)coeff[k].data(),a);assert(bin&&bin.gcount()==a);}
            assert(*max_element(coeff[k].begin(),coeff[k].begin()+max(1,a))<13);
        }
        for(int b=0;b<13;b++){
            Row z{};
            for(int k=end;k>=0;k--)update(z,z,b,coeff[k],0,len[k]);
            f[b].put(z,i);
        }
    }
    assert(bytes==221163452&&bin.peek()==EOF);
    for(int b=0;b<13;b++)f[b].emit(b);
    cerr<<"Elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" seconds.\n";
}
