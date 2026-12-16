// Expand the 45-element relative residue tables to all monomials of B+B.
// Only odd differences of the two parities occur. Output in ascending
// (relative triple index, weight, exponent of a, exponent of q) order.
#include <algorithm>
#include <vector>
#include <fstream>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <array>
#include <string>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
using U=uint8_t;
using Vec=vector<U>;
struct Term {int j,a,z,n,l,c;};
struct Slice {int w,cap;vector<Term> rules;vector<int> heights;array<Vec,144> values;};
static void add(uint32_t* p,const U* v,int n,int c){
 int i=0;
#ifndef PLAIN
 auto scale=_mm256_set1_epi32(c);
 for(;i+8<=n;i+=8){
  auto u=_mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i*)(v+i)));
  auto y=_mm256_loadu_si256((const __m256i*)(p+i));
  _mm256_storeu_si256((__m256i*)(p+i),_mm256_add_epi32(y,_mm256_mullo_epi32(u,scale)));
 }
#endif
 for(;i<n;i++)p[i]+=v[i]*c;
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);
 bool extra=argc==3;
 const int lo=extra?72:51,hi=extra?142:143;
 string b=argv[1];
 ifstream f(b+(extra?".rhsplan":".plan"));
 int n;f>>n;assert(f&&n>=45);
 vector<Slice> A(n);
 for(int i=0;i<n;i++){
  auto& X=A[i];int l,c;f>>X.w>>X.cap>>l;
  assert(f&&X.w>=0&&X.cap>=X.w&&X.cap<=144);
  X.heights.resize(l);
  for(int& x:X.heights){f>>x;assert(f&&x>=0);}
  f>>c;assert(f&&c>=0&&c<=500000);
  X.rules.resize(c);
  for(auto& r:X.rules){
   f>>r.j>>r.z>>r.a>>r.n>>r.l>>r.c;
   assert(f&&r.j>=0&&r.j<i&&r.c>0&&r.c<13&&r.n>=4*r.l&&!(r.n%2));
   assert(X.w==A[r.j].w+r.n+r.a+r.z);
  }
 }
 ifstream src(b+(extra?".tau":".res"),ios::binary);
 if(!extra)for(int t=72;t<=92;t+=2)for(int i=0;i<45;i++){
  int L=(t-A[i].w+1)*(1+(t-72)/4);
  src.ignore(L);assert(src.gcount()==L);
 }
 for(int t=lo;t<=hi;t+=2)for(int i=0;i<45;i++){
  auto& X=A[i];auto& v=X.values[t];
  v.resize((t-X.w+1)*(1+(t-lo)/4));
  src.read((char*)v.data(),v.size());assert(src);
 }
 assert(src.peek()==EOF);
 ofstream out(b+(extra?".rhsval":".hankel"),ios::binary);
 uint64_t words=0,items=0;
 for(int i=0;i<n;i++){
  auto& X=A[i];
  for(int t=lo;t<=min(hi,X.cap);t+=2){
   const int m=1+(t-lo)/4,s=t-X.w+1;
   if(s<=0)continue;
   Vec& v=X.values[t];
   if(i>=45){
    vector<uint32_t> sum(s*m);
    assert(!X.rules.empty());
    for(auto& r:X.rules){
     if(t-r.n<lo)continue;
     auto& Y=A[r.j];
     int k=t-r.n,j=k-Y.w+1,M=1+(k-lo)/4;
     assert(s+r.a<=j&&M+r.l<=m&&Y.values[k].size()==M*j);
     for(int q=0;q<M;q++)add(sum.data()+s*(q+r.l),Y.values[k].data()+j*q+r.a,s,r.c);
    }
    v.resize(s*m);
    for(int h=0;h<s*m;++h)v[h]=U(sum[h]%13);
   }else assert(v.size()==s*m);
   for(int a=0;a<min(s,int(X.heights.size()));a++){
    if(s-1-a>=X.heights[a])continue;
    for(int q=0;q<m;q++){assert(v[s*q+a]<13);out.put(char(v[s*q+a]));}
    words+=m;++items;
   }
  }
 }
 out.close();assert(out);
 cout<<"monomials "<<items<<" coefficients "<<words<<endl;
}

