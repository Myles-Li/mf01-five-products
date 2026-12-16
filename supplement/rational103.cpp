// Classify F_103-rational solutions of six equations in p2,...,p7.
// Two of the variables are eliminated by a linear and a quadratic equation.
#include <cassert>
#include <vector>
#include <array>
#include <fstream>
#include <iostream>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error need asserts
#endif
constexpr int p=103;
struct Term {int c;array<int,6> e;};
using Poly=vector<Term>;
int pw[p][14],iv[p],root[p];
array<int,6> x;
array<Poly,6> F;
int eval(int k){
    int v=0;
    for(auto& t:F[k]){
        int a=t.c;
        for(int j=0;j<6;j++)if(t.e[j])a=(a*pw[x[j]][t.e[j]])%p;
        v+=a;
    }
    return v%p;
}
int found=0;
void check(){
    for(int i:{3,4,5})if(eval(i))return;
    for(int i=0;i<6;i++)assert(!eval(i));
    for(int a:x)cout<<a<<" ";cout<<endl;
    found++;
}
struct Triple {int u,b,c,v;};
vector<Triple> compressed(int k,int j){
    int a[5][4][4][4]={};
    for(auto& t:F[k]){
        int v=t.c;
        for(int i=0;i<2;i++)v=(v*pw[x[i]][t.e[i]])%p;
        int u=t.e[3],b=t.e[j],c=t.e[9-j];
        assert(u+b+c<=3&&b+c<=(k==1?2:3)&&t.e[2]<=4);
        a[t.e[2]][u][b][c]+=v;
    }
    vector<Triple> out;
    for(int i=0;i<=4;i++)for(int u=0;u<=3;u++)
    for(int b=0;b<=3;b++)for(int c=0;c<=3;c++)
    if(a[i][u][b][c]%p)out.push_back({u+4*i,b,c,a[i][u][b][c]%p});
    return out;
}
void coeff(const vector<Triple>& src,int A[4][4],int r,int s,int q){
    int t[4][4][4]={};
    t[0][0][0]=1;
    for(int c=1;c<=3;c++)for(int u=0;u<=c;u++)for(int b=0;b+u<=c;b++){
        t[c][u][b]=(t[c-1][u][b]*r+(u?t[c-1][u-1][b]*s:0)+(b?t[c-1][u][b-1]*q:0))%p;
    }
    for(auto w:src){
        int v=(w.v*pw[x[2]][w.u/4])%p;
        for(int u=0;u<=w.c;u++)for(int b=0;b+u<=w.c;b++)
            A[w.b+b][w.u%4+u]+=v*t[w.c][u][b];
    }
    for(int k=0;k<4;k++)for(int i=0;i<4;i++)A[k][i]%=p;
}
int ev(const int*a,int y){return (a[0]+a[1]*y+a[2]*pw[y][2]+a[3]*pw[y][3])%p;}
void scan(int j,int r,int s,int q,const vector<Triple>& A,const vector<Triple>& B){
    int f[4][4]={},g[4][4]={};
    coeff(A,f,r,s,q);coeff(B,g,r,s,q);
    for(int y=0;y<p;y++){
        int R=(r+s*y)%p;
        auto test=[&](int z){
            int v=ev(g[0],y)+ev(g[1],y)*z+ev(g[2],y)*pw[z][2]+ev(g[3],y)*pw[z][3];
            if(v%p)return;
            x[3]=y;x[j]=z;x[9-j]=(R+q*z)%p;check();
        };
        int a=ev(f[2],y),b=ev(f[1],y),c=ev(f[0],y);
        if(!a){
            if(b)test((p-c)*iv[b]%p);
            else if(!c)for(int z=0;z<p;z++)test(z);
        }else{
            int h=root[(b*b+4*a*(p-c))%p];
            if(h<0)continue;
            int i=iv[2*a%p];
            test(i*(p+h-b)%p);
            if(h)test(i*(2*p-h-b)%p);
        }
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream in(argv[1]);
    for(auto& f:F){
        int k;in>>k;assert(in&&k>0);
        while(k--){Term t;in>>t.c;for(int& a:t.e)in>>a;assert(in);f.push_back(t);}
    }
    for(auto& t:F[0])assert(t.e[3]+t.e[4]+t.e[5]<=1);
    fill(root,root+p,-1);
    for(int i=0;i<p;i++){
        root[i*i%p]=i;pw[i][0]=1;
        for(int k=1;k<14;k++)pw[i][k]=pw[i][k-1]*i%p;
        for(int k=1;k<p;k++)if(i*k%p==1)iv[i]=k;
    }
    for(x[0]=0;x[0]<p;x[0]++)for(x[1]=0;x[1]<p;x[1]++){
        x[2]=x[3]=x[4]=x[5]=0;
        int h=eval(0);x[5]=1;int u=(eval(0)+p-h)%p;x[5]=0;
        int j=u?4:5;
        auto A=compressed(1,j),B=compressed(2,j);
        for(x[2]=0;x[2]<p;x[2]++){
            x[3]=x[4]=x[5]=0;
            int c=eval(0);
            auto slope=[&](int i){x[i]=1;int v=(eval(0)+p-c)%p;x[i]=0;return v;};
            int y=slope(3),z=slope(j),w=slope(9-j);
            if(w){
                int b=p-iv[w];scan(j,b*c%p,b*y%p,b*z%p,A,B);
            }else{
                assert(!z);
                for(x[3]=0;x[3]<p;x[3]++)if((c+y*x[3])%p==0)
                for(x[4]=0;x[4]<p;x[4]++)for(x[5]=0;x[5]<p;x[5]++)
                    if(!eval(1)&&!eval(2))check();
            }
        }
    }
    cerr<<"points "<<found<<endl;
}
