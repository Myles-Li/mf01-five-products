// Incremental ranks of the graded module after fixing the two base parameters to 0.
// Build with assertions enabled. No floating-point arithmetic.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using row=vector<uint8_t>;
struct Term { int x,y,j,v; };
struct Form { int n; vector<Term> terms; };
constexpr int cap=45, max_col=48;
int id[cap+1][cap/3+1][max_col];
vector<row> piv;
int rank_now=0;
void add_row(row &v) {
 for (int p=(int)v.size()-1;p>=0;p--) {
  const int lead=v[p];
  if (!lead) continue;
  auto &b=piv[p];
  if (b.empty()) {
   int inv=1;
   while ((inv*lead)%13!=1) ++inv;
   b.resize(p+1);
   for (int i=0;i<=p;i++) b[i]=(v[i]*inv)%13;
   assert(b[p]==1);
   ++rank_now;
   return;
  }
  for (int i=0;i<p;i++) v[i]=(v[i]+(13-lead)*b[i])%13;
  v[p]=0;
 }
}
int main(int argc,char **argv) {
 assert(argc==2 || argc==3);
 bool rev=argc==3;
 ifstream f(argv[1]);
 assert(f);
 int ncol,nrow;
 f>>ncol>>nrow;
 assert(0<ncol && ncol<=max_col && nrow>0);
 vector<int> wc(ncol);
 for(int &w:wc) {f>>w;assert(0<=w && w<=cap);}
 vector<Form> rows(nrow);
 for(auto &r:rows) {
  int k;f>>r.n>>k;
  assert(r.n>=0 && k>0);
  r.terms.resize(k);
  for(auto &t:r.terms) {
   f>>t.x>>t.y>>t.j>>t.v;
   assert(t.x>=0 && t.y>=0 && t.j>=0 && t.j<ncol && t.v>0 && t.v<13);
   assert(t.x+3*t.y+wc[t.j]<=r.n);
  }
 }
 assert(f);
 string junk;
 assert(!(f>>junk));
 if(rev) reverse(rows.begin(),rows.end());
 int total=0, residue[5]={}, parity[2]={};
 cout<<"grade columns rank dim"<<endl;
 for(int n=0;n<=cap;n++) {
  vector<tuple<int,int,int>> layer;
  for(int j=0;j<ncol;j++)for(int i=n-wc[j];i>=0;i-=3)layer.emplace_back(i,(n-wc[j]-i)/3,j);
  if(rev)reverse(layer.begin(),layer.end());
  for(auto [x,y,j]:layer) {
   assert(!id[x][y][j]);
   piv.emplace_back(); id[x][y][j]=(int)piv.size();
  }
  for(auto &r:rows)for(int i=n-r.n;i>=0;i-=3) {
   const int k=(n-r.n-i)/3;
   row v(piv.size());
   for(auto t:r.terms) {
    int p=id[t.x+i][t.y+k][t.j]-1;
    assert(p>=0 && p<(int)v.size() && !v[p]);
    v[p]=t.v;
   }
   add_row(v);
  }
  const int dim=(int)piv.size()-rank_now;
  assert(dim>=0);
  cout<<n<<' '<<piv.size()<<' '<<rank_now<<' '<<dim<<'\n';
  total+=dim; residue[n%5]+=dim; parity[n%2]+=dim;
 }
 cout<<"total "<<total<<"\nmod5";for(int t:residue)cout<<" "<<t;
 cout<<"\nmod2";for(int t:parity)cout<<" "<<t;cout<<endl;
}

