// Enumerate Q over F13, solving the ninth coefficient for g with no division.
// All polynomials here are ordered by ascending powers of y = 1/x.
#include <array>
#include <cassert>
#include <cstdio>
#ifdef NDEBUG
#error enable assertions
#endif
using P=std::array<int,33>;
using V=std::array<int,3>;
inline int fp(int x) { return (x%13+13)%13; }
int conv(const P& p,const P& q,int n) {
 int x=0;
 for(int i=0;i<=n;++i)x+=p[i]*q[n-i];
 return fp(x);
}
P prod(const P& p,const P& q,int n) {
 P r{};
 for(int i=0;i<=n;++i)r[i]=conv(p,q,i);
 return r;
}
V cross(V x,V y){
 return {fp(x[1]*y[2]-x[2]*y[1]),fp(x[2]*y[0]-x[0]*y[2]),fp(x[0]*y[1]-x[1]*y[0])};
}
int dot(V x,V y){return fp(x[0]*y[0]+x[1]*y[1]+x[2]*y[2]);}
bool projective(V j,V eta,V q) {
 // Test over the ALGEBRAIC CLOSURE, including w=0 and infinity.
 V row[3];
 for(int i=0;i<3;++i)row[i]={fp(4*j[i]),fp(-4*eta[i]),q[i]};
 for(int i=0;i<3;++i){
  V v=cross(row[i],row[(i+1)%3]);
  if(v==V{})continue;
  int d=dot(v,row[(i+2)%3]);
  int h=fp(v[1]*v[1]-v[0]*v[2]);
  std::printf(" cross=(%d,%d,%d) det=%d conic=%d",v[0],v[1],v[2],d,h);
  return !d&&!h;
 }
 return true; // Rank 0 or 1 always has a common projective root.
}

void run(int k){
 int count[12]{},qtested=0;
 // All 13^5 possibilities are indexed uniquely by their base-13 digits.
 for(int code=0;code<371293;++code){
  P Q{1};
  int u=code,at1=1;
  for(int i=1;i<=5;++i){Q[i]=u%13;u/=13;at1+=Q[i];}
  assert(u==0);
  if(!Q[5]||!fp(at1))continue;
  ++qtested;
  // R=(1-y)^(k+1)*Q.  P^vee=(1-y^13)*R+g*y^6*(1-2*y^13).
  P R=Q;
  for(int i=0;i<=k;++i)for(int j=6+i;j>=1;--j)R[j]=fp(R[j]-R[j-1]);
  P r2=prod(R,R,9), r4=prod(r2,r2,9), r8=prod(r4,r4,9);
  int A=conv(r8,r2,9), D=fp(10*conv(r8,R,3));
  if(!D){++count[0]; if(!A)++count[1];} else if(!A) ++count[11];
  // Testing 12 residues also covers simultaneous vanishing of A and D.
  for(int g=1;g<=12;++g){
   if(fp(A+D*g))continue;
   ++count[2];
   if(!D)++count[3];
   P p=R;
   for(int i=0;i<=6+k;++i)p[i+13]=fp(-R[i]);
   p[6]=fp(p[6]+g);p[19]=fp(p[19]-2*g);
   P p2=prod(p,p,16),p3=prod(p,p2,16),p4=prod(p2,p2,16);
   P H=prod(p3,p4,16); // H=P^7(1-7*p1*y^13) mod y^17.
   for(int i=13;i<=16;++i)H[i]=fp(H[i]-7*p[1]*H[i-13]);
   P G{};
   for(int i=17;i<=19;++i)G[i]=fp(conv(H,H,i)-p[i]);
   if(G[17])continue;
   ++count[4];
   if(G[18])continue;
   ++count[5];
   if(G[19])continue;
   ++count[6];
   P B=prod(prod(p4,p4,8),p2,8);
   const int c=fp(7*B[1]);
   for(int i=0;i<=16;++i)assert(conv(H,H,i)==p[i]);
   for(int i=0;i<=9;++i)assert(conv(B,B,i)==H[i]);
   P G12{};
   for(int i=0;i<=9;++i)G12[i]=fp(conv(H,H,i+20)-p[i+20]);
   // 1/B=P^3 mod y^6. quotient entries are L4,L3,L2,L1,E8,E7-B7*E8.
   P T=prod(G12,p3,5);
   if(fp(T[1]-c*T[0]))continue;
   ++count[7];
   if(T[5])continue;
   ++count[8];
   P L{T[0],T[1],T[2],T[3]};
   const bool zero=L==P{};
   if(zero)++count[9];
   P J{},E{},L2=prod(L,L,6);
   for(int i=0;i<=5;++i){
    J[i]=fp(conv(B,B,i+8)-H[i+8]);
    E[i]=fp(G12[i+4]-conv(B,L,i+4));
   }
   assert(J[0]==0&&J[1]==0&&E[0]==T[4]&&fp(E[1]-B[1]*E[0])==0);
   auto pi=[&](P X)->V{
    for(int i=1;i<=5;++i)X[i]=fp(X[i]-B[i]*X[0]);
    return {X[2],X[3],fp(X[5]-c*X[4])};
   };
   V j=pi(J),eta=pi(E),q=pi(L2);
   std::printf("k=%d Q=(%d,%d,%d,%d,%d) g=%d D=%d L=(%d,%d,%d,%d)",k,Q[1],Q[2],Q[3],Q[4],Q[5],g,D,L[0],L[1],L[2],L[3]);
   std::printf(" j=(%d,%d,%d) eta=(%d,%d,%d) q=(%d,%d,%d)",j[0],j[1],j[2],eta[0],eta[1],eta[2],q[0],q[1],q[2]);
   const bool ok=projective(j,eta,q);
   if(ok)++count[10];
   std::printf(" projective=%d\n",int(ok));
  }
 }
 assert(qtested==13*13*13*12*12);
 assert(count[2]==qtested-count[0]-count[11]+count[3]);
 assert(count[3]==12*count[1]);
 std::printf("k=%d Q=%d unknowns=%d | D0=%d both0=%d J=%d J_D0=%d G15=%d G14=%d G13=%d Lrow=%d Erow=%d zeroL=%d projective=%d\n",
  k,qtested,12*qtested,count[0],count[1],count[2],count[3],count[4],count[5],count[6],count[7],count[8],count[9],count[10]);
 std::fflush(stdout);
 assert(!count[9]&&!count[10]);
}
int main(){
 for(int k=1;k<=3;++k)run(k);
}

