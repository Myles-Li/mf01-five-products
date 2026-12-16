#pragma once
// All entries lie between 0 and 12. VNNI uses unsigned x signed products.
// One output lane contains at most (D + 1) n products of size <= 144.
// The caller ensures this number is below INT_MAX/144.
#include <immintrin.h>
#include <intrin.h>
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <algorithm>
#include <cmath>
#include <vector>
#include <string>
#include <cstdio>
#include <chrono>
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <Windows.h>
#ifdef NDEBUG
#error "keep asserts"
#endif
using namespace std;
using Byte=uint8_t;
using U32=uint32_t;
using Clock=chrono::steady_clock;
auto T0=Clock::now();
double seconds(){return std::chrono::duration<double>(Clock::now()-T0).count();}
void startup(){
 assert(SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS));
 int c[4]={}; __cpuidex(c,7,1); assert(c[0]&16); // AVX-VNNI
 setvbuf(stdout,nullptr,_IONBF,0);
}
struct Tile {
 int begin=0,end=0; // inclusive and exclusive input groups of 4
 vector<Byte> A;
};
template<int R>
struct Frame {
 // A panel of R simultaneous vectors packed as 4 consecutive entries each.
 vector<U32> a;
 Frame(int n):a((n+3)/4*R){}
 const U32 *ptr(int group)const{return a.data()+group*R;}
 Byte at(int i,int j)const{return Byte(a[i/4*R+j]>>(8*(i%4)));}
 void set(int i,int j,int x){
  assert(0<=x&&x<13);
  int u=8*(i%4);auto& y=a[i/4*R+j];
  y=(y&~(255u<<u))|(U32(x)<<u);
 }
};
template<int R>
struct Accum{
 vector<int> a;
 Accum(int n):a((n+15)/16*R*16){}
 int*ptr(int i){return a.data()+i*R;}
 int& at(int i,int j){return a[(i/16*R+j)*16+i%16];}
};
struct Packed {
 int nr,nc,blocks,D;
 vector<Tile> entries;
 Packed(int n0,int n1,int depth):nr(n0),nc(n1),blocks((n0+15)/16),D(depth),entries(blocks*(D+1)){
  assert(144LL*(nc+3)*(D+1)<INT_MAX);
 }
 Tile& tile(int i,int j){return entries[i*(D+1)+j];}
 size_t size()const{size_t sz=0;for(auto&x:entries)sz+=x.A.size();return sz;}
 void init(int ib,int j,int lo,int hi){
  auto &t=tile(ib,j);
  if(lo>=hi)return;
  t.begin=lo/4;t.end=(hi+3)/4;t.A.resize(64*(t.end-t.begin));
 }
 void put(int i,int j,int idx,Byte v){
  auto &t=tile(i/16,j);
  assert(0<=i&&i<nr&&idx>=0&&idx<nc&&v<13);
  int k=idx/4-t.begin;
  assert(0<=k&&idx/4<t.end);
  t.A[k*64+(i%16)*4+idx%4]=v;
 }
 template<int R,int T>
 __declspec(noinline) void apply(Accum<R>* out,const Frame<R>*const *src,int lo,int hi)const{
  // src[h] is the vector for x[t_0 - h]. Negative h is allowed if the 
  // corresponding data have already been computed.
  static_assert(R*T<=7);
  if(lo>hi)return;
  for(int i=0;i<blocks;i++){
   __m256i a[R*T],b[R*T];
   for(int r=0;r<R*T;r++){a[r]=_mm256_setzero_si256();b[r]=_mm256_setzero_si256();}
   for(int d=lo;d<=hi;d++){
    auto &t=entries[i*(D+1)+d];
    if(t.begin==t.end)continue;
    const Byte *p=t.A.data();
    const U32 *x0=src[d]->ptr(t.begin),*x1=nullptr,*x2=nullptr,*x3=nullptr,*x4=nullptr,*x5=nullptr;
    if constexpr(T>=2)x1=src[d-1]->ptr(t.begin);
    if constexpr(T>=3)x2=src[d-2]->ptr(t.begin);
    if constexpr(T>=4)x3=src[d-3]->ptr(t.begin);
    if constexpr(T>=5)x4=src[d-4]->ptr(t.begin);
    if constexpr(T>=6)x5=src[d-5]->ptr(t.begin);
    for(int k=0;k<t.end-t.begin;k++,p+=64){
     auto l=_mm256_loadu_si256((const __m256i*)p),h=_mm256_loadu_si256((const __m256i*)(p+32));
#define DOT(index,x,pos) {auto y=_mm256_set1_epi32(x[k*R+pos]);a[index]=_mm256_dpbusd_avx_epi32(a[index],l,y);b[index]=_mm256_dpbusd_avx_epi32(b[index],h,y);}
     DOT(0,x0,0)
     if constexpr(R>=2){DOT(1,x0,1)}
     if constexpr(R>=3){DOT(2,x0,2)}
     if constexpr(R>=4){DOT(3,x0,3)}
     if constexpr(R>=5){DOT(4,x0,4)}
     if constexpr(R>=6){DOT(5,x0,5)}
     if constexpr(R>=7){DOT(6,x0,6)}
     if constexpr(T>=2){DOT(R,x1,0)}
     if constexpr(T>=2&&R>=2){DOT(R+1,x1,1)}
     if constexpr(T>=2&&R>=3){DOT(R+2,x1,2)}
     if constexpr(T>=3){DOT(2*R,x2,0)}
     if constexpr(T>=3&&R>=2){DOT(2*R+1,x2,1)}
     if constexpr(T>=4){DOT(3*R,x3,0)}
     if constexpr(T>=5){DOT(4*R,x4,0)}
     if constexpr(T>=6){DOT(5*R,x5,0)}
#undef DOT
    }
   }
   for(int j=0;j<R*T;j++){
    int *ptr=out[j/R].ptr(i*16)+16*(j%R);
    auto x=(__m256i*)ptr;
    _mm256_storeu_si256(x,_mm256_add_epi32(a[j],_mm256_loadu_si256(x)));
    _mm256_storeu_si256(x+1,_mm256_add_epi32(b[j],_mm256_loadu_si256(x+1)));
   }
  }
 }
};

