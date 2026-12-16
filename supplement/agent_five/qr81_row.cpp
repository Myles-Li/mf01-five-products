// Standalone arithmetic check of the univariate projection.
// Rebuild R,RC,RM,RCC,RCM,RMC,RMM after z=1,a=x,b=x^2+t from the packed source.
// An entry of weight q-w is stored at n if its x-power is q-w-n.
#include <string>
#include <cstring>
// Univariate polynomial row reduction, F13. Input order exact by exponent in z.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <tuple>
using namespace std;
constexpr int W=81, R=287, N=43;
using u8=uint8_t;
struct Row {
 array<u8,W*N> val{};
 int lead=-1, cap=-1;
 void find() { while(lead>=0 && val[lead]==0) --lead; }
};
struct State {
 vector<Row> ps=vector<Row>(W);
 long long count=0;
 
 void add(Row r) {
  while(r.lead>=0) {
   auto &p=ps[r.lead%W];
   if(p.lead<0 || p.lead>r.lead) swap(p,r);
   if(r.lead<0) return;
   int off=r.lead-p.lead;
   assert(off%W==0 && off>=0);
   int coef=r.val[r.lead];
   int b=p.val[p.lead];
   assert(b>=1 && b<13 && coef>0 && coef<13);
   int x=1;
   while ((b*x+coef)%13!=0) ++x;
   assert(x<13);
   for (int j=0;j<=p.lead;j++)r.val[off+j]=(r.val[off+j]+x*p.val[j])%13;
   assert(r.val[r.lead]==0);
   r.find();++count;
   r.cap=max(r.cap,p.cap+off/W);
  }
 }
 int residual(const array<u8,W>& wt)const {
  int total=0;
  for(int i=0;i<W;i++) {
   if(ps[i].lead==-1)return -1;
   assert(ps[i].lead%W==i && ps[i].lead/W>=wt[i]);
   total+=ps[i].lead/W-wt[i];
  }
  return total;
 }
};
using Table=vector<u8>;
constexpr int Block=W*41;
int binom(int n,int k) {
 int x=1;
 for(int i=1;i<=k;i++)x=x*(n-i+1)/i;
 return x;
}
Table load(ifstream &f,int rows,int t,int lim){
 int32_t len=0; f.read((char*)&len,4);
 assert(len>0 && len%6==0);
 Table q(rows*W*lim);
 for(int i=0;i<len;i+=6){
  int j=f.get(),k=f.get(),z=f.get(),a=f.get(),b=f.get(),x=f.get();
  assert(j<rows && k<W && b<=20 && x>0 && x<13);
  int y=1;
  for(int u=0;u<=b && z+2*u<lim;u++){
   auto &p=q[((z+2*u)*rows+j)*W+k];
   p=(p+x*y*binom(b,u))%13;
   y=y*t%13;
  }
 }
 return q;
}
Table times(const Table& a,const Table& b,int lim){
 Table c(Block*lim);
 for(int n=0;n<lim;n++) {
  array<uint32_t,Block> r{};
  for(int i=0;i<=n;i++){
   const auto aa=&a[i*Block],bb=&b[(n-i)*W*W];
   for(int p=0;p<41;p++) for(int k=0;k<W;k++) {
    if(!aa[p*W+k])continue;
    const unsigned sc=aa[p*W+k];
    for(int j=0;j<W;j++) r[p*W+j]+=sc*bb[k*W+j];
   }
  }
  for(int i=0;i<Block;i++)c[n*Block+i]=r[i]%13;
 }
 return c;
}
void make(string src,string dest,int t,int lim) {
 ifstream f(src,ios::binary);
 array<u8,W> wt; array<u8,41> rt;
 f.read((char*)wt.data(),W);f.read((char*)rt.data(),41);
 auto C=load(f,W,t,lim);
 auto M=load(f,W,t,lim);
 auto Z=load(f,41,t,lim);
 assert(f.get()==-1);
 vector<Table> v{Z,times(Z,C,lim),times(Z,M,lim)};
 for(int i=1;i<=2;i++){
  v.push_back(times(v[i],C,lim));
  v.push_back(times(v[i],M,lim));
 }
 ofstream out(dest,ios::binary);assert(out);
 out.write((char*)wt.data(),W);
 for(auto i:{0,3,5,6,8,8,10})for(auto n:rt)out.put(char(n+i));
 for(int n=0;n<lim;n++)for(auto &x:v)out.write((char*)&x[n*Block],Block);
}
int main(int argc,char**argv){
 assert(argc>=5);
 int t=stoi(argv[3]),lim=stoi(argv[4]);
 assert(t>=0 && t<13 && lim>0 && lim<=N);
 make(argv[1],argv[2],t,lim);
 if(lim<N)return 0;
 ifstream f(argv[2],ios::binary);
 array<u8,W> wt;
 array<u8,R> rw;
 f.read((char*)wt.data(),W);f.read((char*)rw.data(),R);
 vector<Row> source(R);
 for(int n=0;n<N;n++)for(int i=0;i<R;i++)for(int j=0;j<W;j++){
  int x=f.get();assert(x>=0 && x<13);
  if(x){
   int power=rw[i]-n;
   assert(power>=wt[j]);
   source[i].val[power*W+j]=x;
  }
 }
 assert(f.get()==-1);
 for(int i=0;i<R;i++){
  source[i].cap=rw[i];source[i].lead=N*W-1;source[i].find();
 }
 if(argc>5) reverse(source.begin(),source.end());
 else stable_sort(source.begin(),source.end(),[](const Row& r,const Row& s){return r.lead<s.lead;});
 State st;
 int i=0;
 for(const auto &s:source) {
  st.add(s);++i;
  if(st.residual(wt)==0)break;
 }
 int h=0;
 for(auto &p:st.ps)h=max(h,p.cap);
 cout<<"input "<<i<<" residual "<<st.residual(wt)<<" reductions "<<st.count<<" cap "<<h<<endl;
}

