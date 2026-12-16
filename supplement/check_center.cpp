// Independent check of a finite-dimensional algebra over F_p, with centre at P=(x^2-1)^16.
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdint>
#include <array>
#include <cassert>
#include <algorithm>
#include <string>
#include <map>
using namespace std;
#ifdef NDEBUG
#error need assertions
#endif
using Key=uint64_t;
using Vec=vector<int>;
using Term=pair<int,int>;
const int n=6,W[n]={1,2,2,3,4,10};
int D,p,N;
int exponent(Key m,int i){return int(m>>(7*i)&127);}
int wt(Key m){int d=0;for(int i=0;i<n;i++)d+=W[i]*exponent(m,i);return d;}
using Poly=vector<pair<Key,int>>;
vector<array<vector<Term>,n>> M;
vector<int> deg;
vector<Key> keys;
vector<Poly> input;
Vec action(int i,const Vec& v){
    Vec r(N,0);
    for(int j=0;j<N;j++)if(v[j])for(auto [k,c]:M[j][i])r[k]+=c*v[j];
    for(auto& z:r)z%=p;
    return r;
}
void step(Vec& v,const Vec& z,int c){
    for(int i=0;i<N;i++)v[i]=(v[i]+c*z[i])%p;
}
Vec eval(int i,const Vec& v){
    Vec r(N,0);
    int d=1000;
    for(int k=0;k<N;k++)if(v[k]){d=deg[k];break;}
    for(auto [m,c]:input[i])if(d+wt(m)<=D){
        auto u=v;
        for(int j=n-1;j>=0;j--)for(int e=0;e<exponent(m,j);e++)u=action(j,u);
        step(r,u,c);
    }
    return r;
}
void verify(){
    Vec t(N,0);t[0]=1;
    for(int k=0;k<N;k++){
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            Vec v(N,0),w(N,0);
            for(auto [l,a]:M[k][i])for(auto [r,b]:M[l][j])v[r]+=a*b;
            for(auto [l,a]:M[k][j])for(auto [r,b]:M[l][i])w[r]+=a*b;
            for(int l=0;l<N;l++)assert((v[l]-w[l])%p==0);
        }
        auto u=t;
        for(int i=0;i<n;i++)for(int e=0;e<exponent(keys[k],i);e++)u=action(i,u);
        for(int i=0;i<N;i++)assert(u[i]==int(k==i));
    }
    for(int k=0;k<6;k++)assert(eval(k,t)==Vec(N,0));
    cout<<"commutation, cyclicity, filtration and six original relations checked"<<endl;
    Vec det(N,0);
    for(int k=0;k<3;k++){
        Vec a=eval(12+k,t);
        for(int s:{1,2}){
            Vec b=eval(9+(k+s)%3,a);
            Vec c=eval(6+(k+3-s)%3,b);
            step(det,c,s==1?p-1:1);
        }
    }
    for(int i=0;i<N;i++)if(det[i]){cout<<"delta nonzero at "<<i<<" degree "<<deg[i]<<endl;return;}
    cout<<"delta is zero"<<endl;
}
int main(int argc,char**argv){
    assert(argc==4);D=stoi(argv[3]);assert(D<64);
    ifstream f(argv[1]);f>>p>>N;
    assert(p>32&&p<256&&N>0&&N<5000);
    for(int i=2;i*i<=p;i++)assert(p%i);
    M.resize(N);
    for(int k=0;k<N;k++){
        Key m;f>>m;assert(f && (m>>42)==0);
        keys.push_back(m);deg.push_back(wt(m));assert(deg[k]<=D);
    }
    assert(keys[0]==0 && is_sorted(deg.begin(),deg.end()));
    for(int k=0;k<N;k++)for(int i=0;i<n;i++){
        int size;f>>size;assert(0<=size&&size<=N);
        int last=-1;
        while(size--){
            int j,c;f>>j>>c;assert(f&&c>0&&c<p&&j>last&&j<N&&deg[j]>=deg[k]+W[i]);
            last=j;M[k][i].emplace_back(j,c);
        }
    }
    ifstream g(argv[2]);int q,r;g>>q>>r;
    assert(q==p&&r==15);
    for(int i=0;i<n;i++){int j;g>>j;assert(j==W[i]);}
    for(int i=0;i<r;i++){
        int count;g>>count;Poly h;
        while(count--){Key m;int a;g>>m>>a;assert(g&&a>=0&&a<p);
            if(a)h.emplace_back(m,a);}
        input.push_back(h);
    }
    cout<<"length "<<N<<" at "<<D<<", characteristic "<<p<<endl;
    verify();
}
