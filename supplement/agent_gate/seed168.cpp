// Enumerate the unit-distance slice d=1 over the prime field only.
// A_i below are the coefficients of F, not of the original M.
#include <cstdio>
#include <cassert>
#include <cstdint>
#include <algorithm>
#ifdef _WIN32
#define NOMINMAX
#include <windows.h>
#endif
#ifdef NDEBUG
#error asserts needed
#endif
constexpr int p=13;
inline int r(int t){return (t%p+p)%p;}
int sq(const int *s,int n,int j){
 int t=0;
 for(int i=std::max(0,j-n);i<=std::min(j,n);i++)t+=s[i]*s[j-i];
 return r(t);
}
void more(int *s,const int *a,int j,int n) {
 for(;j<=n;j++){
  int t=a[j];
  for(int k=1;k<j;++k)t-=s[k]*s[j-k];
  s[j]=r(7*t);
 }
}
int J9(const int* A) {
 int S[10]={1},B[9]={1};more(S,A,1,9);more(B,S,1,8);
 return r(sq(B,8,9)-S[9]);
}
int total[10]={},spot[4]={},lost[4]={};
void evaluate(int *A){
 ++total[0];
 int G[30]={},S[17]={1},B[9]={1},L[4]={};
 more(S,A,1,16);
 for(int j=17;j<=19;j++){
   G[j]=r(sq(S,16,j)-A[j]);
   if(G[j])return;
   ++total[j-16];
 }
 more(B,S,1,8);
 assert(r(sq(B,8,9)-S[9])==0);
 int c=r(7*B[1]);
 for(int j=20;j<=29;j++)G[j]=r(sq(S,16,j)-A[j]);
 for(int j=0;j<4;j++){
   L[j]=G[20+j];
   for(int k=0;k<=8;k++)G[20+j+k]=r(G[20+j+k]-B[k]*L[j]);
 }
 if(r(L[1]-c*L[0]))return;
 ++total[4];
 if(r(G[25]-B[1]*G[24]))return;
 ++total[5];
 printf("#raw");for(int i=1;i<=7;i++)printf(" %d",A[i]);printf("\n");
 int J[6]={},E[6]={},Q[6]={};
 for(int j=0;j<6;j++){
   J[j]=r(sq(B,8,8+j)-S[8+j]);
   E[j]=r(G[24+j]-G[24]*B[j]);
   Q[j]=r(sq(L,3,j)-L[0]*L[0]*B[j]);
 }
 for(int *f:{J,E,Q})f[5]=r(f[5]-c*f[4]);
 int X[]={2,3,5};
 auto minor=[&](int *f,int *g,int i,int j){return r(f[i]*g[j]-f[j]*g[i]);};
 int det=r(J[2]*minor(E,Q,3,5)-J[3]*minor(E,Q,2,5)+J[5]*minor(E,Q,2,3));
 if(det)return;
 ++total[6];
 for(int i:X)for(int j:X)if(i<j){
   int s=minor(J,Q,i,j),u=minor(J,E,i,j),v=minor(E,Q,i,j);
   if(r(s*s-4*u*v))return;
 }
 ++total[7];
 int P[6]={};
 P[2]=r(2*L[2]+L[0]*(c*c-B[2]));
 P[3]=r(2*L[3]+2*c*L[2]-L[0]*B[3]);
 assert(Q[2]==r(L[0]*P[2])&&Q[3]==r(L[0]*P[3]));
 int ss=minor(J,P,2,3),uu=minor(J,E,2,3),vv=minor(E,P,2,3);
 int prim=r(L[0]*ss*ss-4*uu*vv);
 int g0=0;for(int i=0;i<=7;i++)g0=r(g0-A[i]);
 if(prim){++lost[(A[7]?2:0)+(g0?1:0)]; if(g0)printf("# excluded prime-value g point R' %d\n",prim);return;}
 ++total[8];

 int g=0;for(int i=0;i<=7;i++)g=r(g-A[i]);
 int k=(A[7]?2:0)+(g?1:0);
 ++spot[k];
 {
  for(int i=1;i<=7;i++)printf("%d ",A[i]);
  printf("%d %d %d %d %d %d %d %d %d %d\n",g,L[0],L[2],L[3],J[2],J[3],J[5],E[2],E[3],E[5]);
 }
}
int main(){
#ifdef _WIN32
 assert(SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS));
#endif
 int A[32]={1};
 for(int i=0;i<371293;i++){
  int y=i;
  for(int j=1;j<=5;j++){A[j]=y%p;y/=p;}
  A[6]=A[7]=0;
  int c=J9(A);
  A[6]=1;
  int u=r(J9(A)-c);
  A[6]=0;A[7]=1;
  int v=r(J9(A)-c);
  assert(v==r(2*(A[2]+4*A[1]*A[1])));
  assert(u==r(2*A[3]+10*A[1]*A[1]*A[1]+3*A[1]*A[2]));
  for(int f=0;f<p;f++)for(int w=0;w<p;w++)if(!r(c+u*f+v*w)){
    A[6]=f;A[7]=w;
    int g=0;for(int j=0;j<=7;j++){A[13+j]=r(-A[j]);g=r(g-A[j]);}
    A[19]=r(A[19]+g);
    evaluate(A);
  }
 }
 for(int i=0;i<9;i++)printf("layer %d %d\n",i,total[i]);
 for(int i=0;i<4;i++)printf("v=%d g=%d count %d\n",i/2,i%2,spot[i]);
}
