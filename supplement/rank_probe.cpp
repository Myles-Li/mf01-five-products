// Single-threaded weighted Macaulay exploration, not a characteristic-zero proof.
// Implicit homogenizer. An added row at degree d has its four multiples
// offered at d+1,...,d+4; rows from lower degrees remain in the space.
#include <vector>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <unordered_map>
#include <cassert>
#include <string>
#include <chrono>
using namespace std;
struct Term {int j, c;};
using Row=vector<Term>;
int main(int argc,char** argv) {
    assert(argc==3);
    int D=stoi(argv[2]);
    assert(D>=25 && D<=63);
    ifstream in(argv[1]);
    int p=0,n=0;
    in>>p>>n;
    assert(in && p>32 && p<10000 && n==6);
    vector<int> inv(p);
    inv[1]=1;
    for(int i=2;i<p;i++){inv[i]=p-(p/i)*inv[p%i]%p;assert((i*inv[i])%p==1);}
    auto code=[](int a,int b,int c,int d){return a*262144+b*4096+c*64+d;};
    vector<int> mon;
    vector<int> stop;
    unordered_map<int,int> number;
    for(int k=0;k<=D;k++){
        for(int a=k;a>=0;--a)
        for(int b=(k-a)/2;b>=0;--b)
        for(int c=(k-a-2*b)/3;c>=0;--c){
            int r=k-a-2*b-3*c;
            if(r%4) continue;
            int key=code(a,b,c,r/4);
            number[key]=(int)mon.size(); mon.push_back(key);
        }
        stop.push_back((int)mon.size());
    }
    int N=(int)mon.size();
    vector<vector<Row>> polys(D+1);
    for(int k=0;k<n;++k){
        int d,L;
        in>>d>>L;
        Row h;
        while(L--){
            int a,b,c,e,y;
            in>>a>>b>>c>>e>>y;
            assert(in && a+2*b+3*c+4*e<=d);
            h.push_back({number.at(code(a,b,c,e)),y});
        }
        polys[d].push_back(h);
    }
    vector<vector<int>> shifts(5,vector<int>(N,-1));
    for(int r=1;r<=4;r++)
        for(int i=0;i<stop[D-r];i++)
            shifts[r][i]=number.at(mon[i]+(1<<(6*(4-r))));
    vector<Row> rows(N);
    assert(1LL*N*p*p<2000000000LL);
    vector<int> buf(N,0);
    vector<int> source(N,-1);
    int birth=0;
    vector<vector<int>> added(D+1);
    int rank=0;
    size_t total=0;
    auto put=[&](const Row& g,int offset,int d,int ancestor){
        int last=-1;
        for(auto [index,y]:g){
            int j=offset?shifts[offset][index]:index;
            assert(j>=0 && j<stop[d]);
            buf[j]=y;
            last=max(last,j);
        }
        int q=-1;
        bool original=true;
        for(int i=last;i>=0;--i){
            if(!buf[i])continue;
            int b=(int)(buf[i]%p);
            buf[i]=0;
            if(!b)continue;
            if(rows[i].empty()){
                q=i;
                source[i]=original?ancestor:birth++;
                rows[i].push_back({i,1});
                int s=inv[b];
                for(int j=i-1;j>=0;--j) if(buf[j]){
                    int w=(int)(buf[j]%p)*s%p;
                    if(w)rows[i].push_back({j,w});
                    buf[j]=0;
                }
                added[d].push_back(i);
                rank++; total+=rows[i].size();
                break;
            }
            original=false;
            int w=p-b;
            const Row &row=rows[i];
            for(size_t k=1;k<row.size();++k)
                buf[row[k].j]+=w*row[k].c;
        }
        return q;
    };
    auto start=chrono::steady_clock::now();
    for(int d=0;d<=D;d++){
        vector<pair<int,int>> jobs;
        for(int r=1;r<=4 && r<=d;r++)
            for(int j:added[d-r])jobs.push_back({j,r});
        for(auto [j,r]:jobs) {
            int to=shifts[r][j];
            if(source[to]!=source[j])put(rows[j],r,d,source[j]);
        }
        for(const auto& f:polys[d])put(f,0,d,birth++);
        double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        if(d>=30)cout<<d<<" columns "<<stop[d]<<" dim "<<stop[d]-rank<<" entries "<<total<<" sec "<<seconds<<endl;
        if(total>21000000 || seconds>110.0)break;
    }
}
