#include <algorithm>
#include <fstream>
#include <cassert>
#include <array>
#include <string>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <iostream>
#include <chrono>
#ifndef PLAIN
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error disable NDEBUG
#endif
using namespace std;
using Key=uint32_t;
using U8=uint8_t;
using U16=uint16_t;
// Coordinates are a,b,d,Lambda and the module component. z fills the weight.
Key encode(int a,int b,int d,int h,int k){
    assert(a>=0&&b>=0&&d>=0&&h>=0&&k>=0&&a<128&&b<64&&d<64&&h<64&&k<64);
    return (a<<24)|(b<<18)|(d<<12)|(h<<6)|k;
}
vector<Key> mon(int m,int k){
    vector<Key> v;
    for(int a=0;a<=m;++a)for(int b=0;a+2*b<=m;++b)
        for(int d=0;a+2*b+4*d<=m;++d)for(int h=0;a+2*b+4*d+5*h<=m;++h)
            v.push_back(encode(a,b,d,h,k));
    return v;
}
struct Equation{int w; vector<pair<Key,int>> f;};
void axpy(U16 *y,U8 const*x,int n,int a){
    int i=0;
#ifndef PLAIN
    auto s=_mm256_set1_epi16(short(a));
    for(;i+16<=n;i+=16) {
        auto h=_mm_loadu_si128((__m128i const*)(x+i));
        auto p=_mm256_mullo_epi16(s,_mm256_cvtepu8_epi16(h));
        auto r=_mm256_loadu_si256((__m256i const*)(y+i));
        _mm256_storeu_si256((__m256i*)(y+i),_mm256_add_epi16(r,p));
    }
#endif
    for(;i<n;++i)y[i]+=x[i]*a;
}


