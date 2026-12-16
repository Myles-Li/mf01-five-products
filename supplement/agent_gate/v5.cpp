// Weighted row propagation for five homogeneous equations over F13.
// Input each relation as weight, number of terms; terms coefficient and five exponents.
// The only conclusion returned is a membership v^d in the ideal.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <cstdint>
#include <utility>
using namespace std;
using Row=vector<unsigned char>;
using Work=vector<unsigned>;
using Key=uint64_t;
using Rel=vector<pair<Key,int>>;
const int D=95;
const Key one[5]={1,256,65536,16777216,4294967296ULL};
const unsigned inv[13]={0,1,7,9,10,8,11,2,5,3,4,6,12};
bool divides(Key m,int i){return m/one[i]%256>0;}
int wt(Key m){int w=0;for(int i=0;i<5;i++)w+=(i+1)*(m/one[i]%256);return w;}
struct Layer{
 map<Key,Row> r;
 vector<Key> std;
};
Layer L[D+1];
auto start=chrono::steady_clock::now();
void guard(){
 if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>16){
    puts("soft time cap");exit(2);
 }
}
void add(Work& z, const Row& a, unsigned k, int start=0){
 assert(a.size()==z.size()&&k<13);
 for(int j=start;j<z.size();j++)z[j]+=k*a[j];
}
Row compact(const Work& z){
 Row y(z.size());for(int i=0;i<z.size();i++)y[i]=z[i]%13;return y;
}
struct Reduce {
 vector<Row> piv;
 int n;
 Reduce(int dim):piv(dim),n(dim){}
 void insert(Work& z){
  for(int i=0;i<n;i++){
    int k=z[i]%13;
    if(!k)continue;
    if(!piv[i].empty())add(z,piv[i],13-k,i);
    else{
     piv[i].resize(n);
     for(int j=i;j<n;j++)piv[i][j]=z[j]%13*inv[k]%13;
     return;
    }
  }
 }
};
int main(){
 int d,nt;
 vector<vector<Rel>> rel(D+1);
 while(scanf("%d%d",&d,&nt)==2){
  assert(d>=1&&d<=21);
  Rel r;
  for(int s=0;s<nt;s++){
   int k;Key m=0;int ok=scanf("%d",&k);assert(ok==1&&k>=1&&k<=12);
   for(int i=0;i<5;i++){int p;ok=scanf("%d",&p);assert(ok==1&&p>=0&&p<=21);m+=one[i]*p;}
   assert(wt(m)==d);
   r.emplace_back(m,k);
  }
  rel[d].push_back(r);
 }
 L[0].r[0]={1};L[0].std={0};
 for(d=1;d<=D;d++){
  guard();
  auto &cur=L[d];auto &r=cur.r;
  for(int i=0;i<5&&i<d;i++)for(auto b:L[d-i-1].std)r[b+one[i]]={};
  vector<Key>C;
  for(auto& kv:r){
   auto m=kv.first;bool free=true;
   for(int i=0;i<5;i++)if(divides(m,i)){
    auto& S=L[d-i-1].std;
    if(!binary_search(S.begin(),S.end(),m-one[i]))free=false;
   }
   if(free)C.push_back(m);
  }
  const int n=(int)C.size();
  if(n>1300||r.size()>4000){puts("soft width cap");return 2;}
  Reduce H(n);
  // Keys increase with exponent of v, then c, b, p, a. Every reduction strictly increases key.
  for(auto it=r.rbegin();it!=r.rend();++it){
   auto m=it->first;auto& val=it->second;
   auto q=lower_bound(C.begin(),C.end(),m);
   if(q!=C.end()&&*q==m){val.assign(n,0);val[q-C.begin()]=1;continue;}
   bool first=true;
   for(int i=0;i<5;i++)if(divides(m,i)){
    auto &prev=L[d-i-1];Key b=m-one[i];
    if(binary_search(prev.std.begin(),prev.std.end(),b))continue;
    auto &A=prev.r.at(b);Work z(n);
    for(int k=0;k<A.size();k++)if(A[k]){
      Key u=prev.std[k]+one[i];assert(u>m);
      add(z,r.at(u),A[k]);
    }
    if(first){val=compact(z);first=false;}
    else{add(z,val,12);H.insert(z);}
   }
   assert(!first);
  }
  // A non-border monomial in an input relation is reduced by multiplying its smaller parent.
  for(auto& eq:rel[d]){
   Work z(n);
   for(auto& kv:eq){
    Key b=kv.first;
    int lo=0;
    while(lo<5&&!divides(b,lo))lo++;
    assert(lo<5);
    // Use a general recursive lookup if the input term is not a border.
    auto reduce=[&](auto&& self,Key a,int h)->Row{
      auto it=L[h].r.find(a);if(it!=L[h].r.end())return it->second;
      int i=0;while(i<5&&!divides(a,i))i++;
      assert(i<5);
      auto row=self(self,a-one[i],h-i-1);
      auto& S=L[h-i-1].std;
      int width=h==d?n:(int)L[h].std.size();
      Work u(width);
      for(int j=0;j<S.size();j++)if(row[j])add(u,L[h].r.at(S[j]+one[i]),row[j]);
      return compact(u);
    };
    add(z,reduce(reduce,b,d),kv.second);
   }
   H.insert(z);
  }
  for(int i=0;i<n;i++)if(H.piv[i].empty())cur.std.push_back(C[i]);
  int t=(int)cur.std.size();
  vector<Row> table(n,Row(t));
  int ord=t;
  for(int i=n-1;i>=0;i--){
   if(H.piv[i].empty()){table[i][--ord]=1;continue;}
   Work z(t);
   for(int j=i+1;j<n;j++)if(H.piv[i][j])add(z,table[j],13-H.piv[i][j]);
   table[i]=compact(z);
  }
  for(auto& kv:r){
   Work z(t);
   for(int j=0;j<n;j++)if(kv.second[j])add(z,table[j],kv.second[j]);
   kv.second=compact(z);
   for(int j=0;j<t;j++)assert(!kv.second[j]||cur.std[j]>=kv.first);
  }
  if(d%5==0){
   printf("weight %d, border %zu, candidates %d, kept %d\n",d,r.size(),n,t);fflush(stdout);
   auto it=r.find(one[4]*(d/5));
   if(it!=r.end()&&it->second==Row(t)){
    printf("v^%d belongs to the ideal.\n",d/5);return 0;
   }
  }
  if(d>=22){if(d==22)for(int b=0;b<d-5;b++)L[b]=Layer();L[d-5]=Layer();}
 }
 return 1;
}
