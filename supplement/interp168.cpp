// Combine quadratic-extension samples using inverse Vandermonde over F13.
// 42 pairs determine 84 coefficients. Two additional points check all entries.
#include <cstdio>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <string>
#include <immintrin.h>
#include <cassert>
#ifdef NDEBUG
#error "checks required"
#endif
using namespace std;
using Byte=uint8_t;
constexpr int N=42;
constexpr int P=84;
constexpr int trials=44;
constexpr int stride=16;
int main(){
    ifstream in("scalar.meta");
    int n,m,t,b,d;in>>n>>m>>t>>b>>d;
    assert(in&&n==1995&&m==3026&&t==7&&d==166&&b==2);
    int j;
    for(int i=0;i<n;i++)in>>j;
    vector<int> cw(m),rw(n+t);
    for(int&v:cw)in>>v;
    for(int&v:rw)in>>v;
    assert(in&&is_sorted(cw.begin(),cw.end()));
    Byte w[88][84];ifstream raw("weights.bin",ios::binary);
    raw.read((char*)w,sizeof(w));assert(raw);
    for(auto&row:w)for(Byte v:row)assert(v<13);
    ifstream inputs[trials];
    vector<uint16_t> Q[trials];
    int width=(m+15)&~15;
    for(int h=0;h<trials;h++){
        int q=h<N?13+h:(h==42?2:67);
        inputs[h].open("pairs/pair"+to_string(q)+".dat",ios::binary);assert(inputs[h]);
        Q[h].resize(width*stride);
    }
    ofstream dst("scalar.bin",ios::binary);
    vector<Byte> v(width);
    for(int i=0;i<n+t;i++){
        if(i%stride==0){
            int sz=m*min(stride,n+t-i);
            for(int h=0;h<trials;h++){
                inputs[h].read((char*)Q[h].data(),sz*2);assert(inputs[h]);
                for(int j=0;j<sz;j++)assert((Q[h][j]&255)<13&&(Q[h][j]>>8)<13);
            }
        }
        const int r=rw[i],base=(i%stride)*m;
        for(int k=0;k<88;k++){
            for(int j=0;j<m;j+=16){
                auto y=_mm256_setzero_si256();
                for(int h=0;h<N;h++){
                    auto x=_mm256_loadu_si256((const __m256i*)(Q[h].data()+base+j));
                    auto z=_mm256_set1_epi16(short(w[k][2*h]+256*w[k][2*h+1]));
                    y=_mm256_add_epi16(y,_mm256_maddubs_epi16(x,z));
                }
                // bound = 84*144 = 12096 per word
                auto q=_mm256_mulhi_epu16(y,_mm256_set1_epi16(5041));
                auto z=_mm256_set1_epi16(13);
                auto p=_mm256_sub_epi16(y,_mm256_mullo_epi16(q,z));
                p=_mm256_min_epu16(p,_mm256_sub_epi16(p,z));
                auto x=_mm_packus_epi16(_mm256_castsi256_si128(p),_mm256_extracti128_si256(p,1));
                _mm_storeu_si128((__m128i*)(v.data()+j),x);
            }
            if(k>=P){
                for(int j=0;j<m;j++)assert(v[j]==((Q[k/2][base+j]>>(8*(k%2)))&255));
                continue;
            }
            const int len=int(upper_bound(cw.begin(),cw.end(),r-2*k)-cw.begin());
            for(int j=len;j<m;j++)assert(!v[j]);
            dst.write((char*)v.data(),len);
        }
    }
    for(auto&f:inputs)assert(f.peek()==EOF);
    assert(dst&&dst.tellp()==221163452);dst.close();
    cout<<"Degree constraints and two extra evaluations verified."<<endl;
}
