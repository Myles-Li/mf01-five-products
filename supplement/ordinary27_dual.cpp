// Transposed homogeneous equations on the 45-element relative basis.
// Every computed equation (including dependent rows) is checked. Field F_13.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using U=uint8_t;
using Row=vector<U>;
using Triple=array<int,3>;
static int wt(Triple x){return 3*x[0]+5*x[1]+6*x[2];}
static int inv(int a){for(int i=1;i<13;++i)if((a*i)%13==1)return i;abort();}
const int D=45,L=73,MAXT=143;
const int nr=90;
static string fileBase;
static vector<Triple> basis;
static int W[D];
static map<Triple,int> by;
struct Term {U j,a,z,n,l,c;}; // n=weight drop, l=q exponent
struct Eq {
 int degree=0;
 vector<Term> top,lower;
};
static vector<Eq> gate(nr),last(D);
static void loadMatrix(int d,vector<Eq>& rows,int off){
 ifstream f(fileBase+"_"+to_string(d)+".tbl");
 int n,h,i,j,s;f>>n>>h;assert(f&&n==45&&d==h);
 for(int r=0;r<D;++r){
  Triple t; f>>t[0]>>t[1]>>t[2];
  if(basis.size()==r){basis.push_back(t);W[r]=wt(t);by[t]=r;}
  else assert(t==basis[r]);
  rows[off+r].degree=d+W[r];
 }
 while(f>>i>>j>>s){
  assert(0<=i&&i<D&&0<=j&&j<D&&s>0);
  Eq& e=rows[off+i];
  for(int k=0;k<s;k++){
   int z,a,p,q,c;
   f>>z>>a>>p>>q>>c;
   int n=2*p+4*q;
   assert(f&&min({z,a,p,q})>=0&&c>0&&c<13&&W[j]+z+a+n==e.degree);
   (n?e.lower:e.top).push_back(Term{U(j),U(a),U(z),U(n),U(q),U(c)});
  }
 }
 assert(f.eof()&&by.size()==D);
}

inline void add32(uint32_t *p,const U *v,int n,int c){
 int i=0;
#ifndef PLAIN
 __m256i s=_mm256_set1_epi32(c);
 for(;i+8<=n;i+=8){
  auto t=_mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i*)(v+i)));
  auto x=_mm256_loadu_si256((const __m256i*)(p+i));
  _mm256_storeu_si256((__m256i*)(p+i),_mm256_add_epi32(x,_mm256_mullo_epi32(s,t)));
 }
#endif
 for(;i<n;i++)p[i]+=c*v[i];
}
// Compile reductions using earlier pivot rows. Each row stores its original index,
// its elimination factors and its normalized residual, indexed by pivot column.
struct Solve {
 struct Step {int id,scale; vector<uint16_t> col;Row factors;};
 vector<Step> op;
 vector<Row> red;
 int n;
 void factor(const vector<Row>& A){
  n=int(A[0].size()); red.resize(n);op.reserve(A.size());
  assert(n<65535&&A.size()<50000);
  int r=0;
  for(auto& a:A){
   vector<uint32_t> v(a.begin(),a.end());
   assert(a.size()==n);
   Step b{-1,0};
   for(int i=0;i<n;i++){
    int c=v[i]%13;
    if(!c)continue;
    if(red[i].empty()){
     b.id=i;b.scale=inv(c);++r;
     auto& u=red[i];u.resize(n);
     for(int j=i;j<n;j++)u[j]=U((v[j]%13)*b.scale%13);
     break;
    }
    b.col.push_back(uint16_t(i));b.factors.push_back(U(13-c));
    add32(v.data()+i,red[i].data()+i,n-i,13-c);
   }
   op.push_back(move(b));
  }
  cerr<<"rank "<<r<<" / "<<n<<" rows "<<op.size()<<endl;
  assert(r==n);
 }
 vector<Row> solve(const vector<Row>& rhs)const{
  int m=int(rhs[0].size());
  vector<Row> res(n);
  assert(op.size()==rhs.size());
  for(int i=0;i<int(op.size());i++){
   auto& b=op[i];
   assert(rhs[i].size()==m);
   vector<uint32_t> v(rhs[i].begin(),rhs[i].end());
   for(int j=0;j<int(b.col.size());j++){
    assert(res[b.col[j]].size()==m);
    add32(v.data(),res[b.col[j]].data(),m,b.factors[j]);
   }
   if(b.id<0){
    for(auto x:v)assert(x%13==0);
   }else{
    auto& y=res[b.id];y.resize(m);
    for(int j=0;j<m;++j)y[j]=U((v[j]%13)*b.scale%13);
   }
  }
  for(int i=n-1;i>=0;--i){
   vector<uint32_t> v(res[i].begin(),res[i].end());
   for(int j=i+1;j<n;++j)if(red[i][j])add32(v.data(),res[j].data(),m,13-red[i][j]);
   for(int j=0;j<m;j++)res[i][j]=U(v[j]%13);
  }
  return res;
 }
};
static Solve mainStep,extraStep;
static int first[D+1];
static void prepare(){
 for(int i=0;i<D;i++)first[i+1]=first[i]+(L+1-W[i]);
 vector<Row> A,B;
 for(auto& e:gate){
  for(int a=0;a<=L-e.degree;a++){
   Row v(first[D]);
   for(auto t:e.top){
    int j=first[t.j]+t.a+a;assert(j<first[t.j+1]);assert(!v[j]);v[j]=t.c;
   }
   A.push_back(move(v));
  }
  Row v(D);
  for(auto t:e.top)if(!t.z){assert(!v[t.j]);v[t.j]=t.c;}
  B.push_back(move(v));
 }
 mainStep.factor(A);extraStep.factor(B);
}

// Layer: for each basis element i and q exponent l, a contiguous z,a row.
struct Layer{
 int t=0,nq=0;
 vector<Row> v;
 void init(int k,int b){
  assert(k>=b&&!((k-b)&1));t=k;nq=(k-b)/4+1;
  for(int i=0;i<D;++i){assert(k>=W[i]);v.emplace_back(nq*size(i));}
 }
 int size(int i)const{return t-W[i]+1;}
 U *ptr(int i,int q){return &v[i][q*size(i)];}
 const U *get(int i,int q)const{return &v[i][q*size(i)];}
};
static Layer tau[MAXT+1],pairing[MAXT+1];
static void loadTau(){
 ifstream f(fileBase+".txt");
 char t;int z,a,c,e,g,x;
 auto& A=tau[72];A.init(72,72);
 int r=0;
 while(f>>t>>z>>a>>c>>e>>g){
  if(t=='B')continue;
  f>>x;assert(f&&t=='T'&&x>0&&x<13);
  auto i=by.find({c,e,g});
  if(i==by.end())continue;
  assert(z+a+W[i->second]==72);
  A.ptr(i->second,0)[a]=x;++r;
 }
 assert(f.eof()&&r>0);cerr<<"top values loaded "<<r<<endl;
}
// Contribution from terms of f at weight t. Optional inclusion of top part.
static Row apply(const Layer *X,int b,int t,const Eq& e,bool all){
 int n=t-e.degree+1,m=(t-b)/4+1;
 assert(n>0&&m>0);
 vector<uint32_t> v(m*n);
 assert((e.top.size()+e.lower.size())*144ULL<0xffffffffULL);
 auto use=[&](const vector<Term>& terms){
  for(auto h:terms)if(t-h.n>=b){
   const auto& y=X[t-h.n];assert(y.t==t-h.n);
   assert(h.l+y.nq<=m&&h.a+n<=y.size(h.j));
   for(int q=0;q<y.nq;q++)
    add32(&v[(h.l+q)*n],y.get(h.j,q)+h.a,n,h.c);
  }
 };
 if(all)use(e.top);
 use(e.lower);
 Row ans(m*n);
 for(int j=0;j<m*n;j++)ans[j]=U(v[j]%13);
 return ans;
}
static void verify(const Layer*X,int b,int t){
 for(auto& e:gate)if(e.degree<=t){
  auto v=apply(X,b,t,e,true);
  for(auto a:v)assert(!a);
 }
}
static void solveLayer(Layer *X,int b,int t){
 auto& Z=X[t];Z.init(t,b);int m=Z.nq;
 vector<Row> rhs,base;
 for(auto& e:gate){
  Row v=apply(X,b,t,e,false);
  for(auto& x:v)x=U((13-x)%13);
  int n=t-e.degree+1;
  for(int a=0;a<=L-e.degree;a++){
   Row e1(m);
   for(int q=0;q<m;++q)e1[q]=v[q*n+a];
   base.push_back(move(e1));
  }
  rhs.push_back(move(v));
 }
 auto v=mainStep.solve(base);
 for(int i=0;i<D;i++)for(int a=0;a<=L-W[i];a++)
  for(int q=0;q<m;q++)Z.ptr(i,q)[a]=v[first[i]+a][q];
 for(int d=L+1;d<=t;d++){
  vector<Row> w(nr,Row(m));
  for(int i=0;i<nr;i++){
   auto& e=gate[i];
   int n=t-e.degree+1,a=d-e.degree;
   uint32_t val[32]={};
   assert(m<=32&&a>=0&&a<n);
   for(auto h:e.top)if(h.z){
    int l=a+h.a;
    assert(l<d-W[h.j]);
    const U *u=Z.get(h.j,0)+l;
    for(int q=0;q<m;++q)val[q]+=(13-h.c)*u[q*Z.size(h.j)];
   }
   for(int q=0;q<m;++q)w[i][q]=U((val[q]+rhs[i][n*q+a])%13);
  }
  auto out=extraStep.solve(w);
  for(int i=0;i<D;i++)for(int q=0;q<m;++q)Z.ptr(i,q)[d-W[i]]=out[i][q];
 }
 // Check even the pivot equations directly, independently of the solves.
 for(int i=0;i<nr;i++){
  auto& e=gate[i];int n=t-e.degree+1;
  vector<uint32_t> x(m*n);
  for(auto h:e.top)for(int q=0;q<m;q++)add32(&x[q*n],Z.get(h.j,q)+h.a,n,h.c);
  for(int j=0;j<m*n;++j)assert(x[j]%13==rhs[i][j]);
 }
}
static void save(ofstream&out,const Layer&Z){
 uint64_t terms=0;
 for(auto& v:Z.v){out.write((const char*)v.data(),v.size());terms+=v.size();}
 assert(out);
 cerr<<"t "<<Z.t<<" terms "<<terms<<" elapsed "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);
 int cap=argc==3?atoi(argv[2]):143;
 bool tau_only=cap<0;
 if(tau_only)cap=-cap;
 assert(73<=cap&&cap<=143);
 fileBase=argv[1];
 loadMatrix(17,gate,0);
 loadMatrix(19,gate,D);
 loadMatrix(21,last,0);
 loadTau();
 prepare();
 ofstream out(fileBase+(tau_only?".tau":".res"),ios::binary);
 assert(out);
 verify(tau,72,72);save(out,tau[72]);
 for(int t=74;t<=(tau_only?cap:92);t+=2){solveLayer(tau,72,t);save(out,tau[t]);}
 if(tau_only){out.close();assert(out);return 0;}
 for(int t=51;t<=71;t+=2){
  auto& Z=pairing[t];Z.init(t,51);
  for(int i=0;i<D;i++)Z.v[i]=apply(tau,72,t+21,last[i],true);
  verify(pairing,51,t);save(out,Z);
 }
 for(int t=73;t<=cap;t+=2){solveLayer(pairing,51,t);save(out,pairing[t]);}
 out.close();assert(out);
 return 0;
}

