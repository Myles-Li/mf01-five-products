#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <utility>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
constexpr int weights[]={0,3,6,9,12,15,18,6,12};
constexpr int blocks[]={17,19,21,25,20,21,34,23,25,37};
constexpr int width=71*36*18*15*9;
int key(int a,int b,int d,int h,int k){
    assert(0<=a&&a<71&&0<=b&&b<36&&0<=d&&d<18&&0<=h&&h<15&&0<=k&&k<9);
    return ((((a*36+b)*18+d)*15+h)*9+k);
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);ifstream in(argv[1]),cert(argv[2]);assert(in&&cert);
    int top,k,n;in>>top>>k>>n;assert(top==70&&k==9&&n==90);
    for(int x:weights){int t;in>>t;assert(t==x);}
    vector<vector<pair<int,int>>> terms(n);
    int w[90];
    for(int j=0;j<n;j++){
        int m;in>>w[j]>>m;assert(in&&w[j]==blocks[j/9]+weights[j%9]&&m>=0);
        for(int i=0;i<m;i++){
            int k,a,b,d,h,c;in>>k>>a>>b>>d>>h>>c;
            assert(in&&0<c&&c<13);
            auto id=key(a,b,d,h,k);
            assert(weights[k]+a+2*b+4*d+5*h<=w[j]);
            terms[j].emplace_back(id,c);
        }
    }
    vector<unsigned> sums(width);
    int K,D,J,A,B,L,H,C,total=-1,count=0;
    while(cert>>K>>D>>J>>A>>B>>L>>H>>C){
        if(total<0)total=D;
        assert(0<=D&&D<=top&&D==total&&K==0&&0<=J&&J<n&&0<C&&C<13);
        int offset=key(A,B,L,H,0);
        assert(A+2*B+4*L+5*H+w[J]<=D);
        for(auto [m,c]:terms[J]){
            auto &s=sums.at(offset+m);
            s=(s+C*c)%13;
        }
        count++;
    }
    assert(cert.eof()&&count);
    int a0=argc==5?atoi(argv[4]):0,l=atoi(argv[3]);
    assert(a0+5*l<=total);
    int one=key(a0,0,0,l,0);
    for(int j=0;j<width;j++)assert(sums[j]==unsigned(j==one));
    cout<<"Verified "<<count<<" multipliers, 9 entries. Target z^"<<total-a0-5*l<<" a^"<<a0<<" Lambda^"<<l<<"\n";
}
