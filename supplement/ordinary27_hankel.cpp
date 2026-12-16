// Gaussian rank over F_13. Rows and columns ordered by their weights.
// Input is the moment dictionary for the odd x even pairing, and optional RHS.
#include <cstdio>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
using U=uint8_t;
using V=vector<U>;
static int iv(int x){for(int i=1;i<13;i++)if(x*i%13==1)return i;abort();}
inline __m256i mod13(__m256i x){
 __m256i q=_mm256_srli_epi16(_mm256_mulhi_epu16(x,_mm256_set1_epi16(20165)),2);
 return _mm256_sub_epi16(x,_mm256_mullo_epi16(q,_mm256_set1_epi16(13)));
}
static const int B=96; // 12+144*96<32768
static void update(U* row,const U* factor,const U* bank,int size,int count,int scale){
 assert(size%32==0&&count<=B);
#ifndef PLAIN
 if(scale==1){
  for(int j=0;j<size;j+=32){
   auto x=_mm256_loadu_si256((const __m256i*)(row+j));
   auto l=_mm256_unpacklo_epi8(x,_mm256_setzero_si256()),r=_mm256_unpackhi_epi8(x,_mm256_setzero_si256());
   for(int i=0;i<count;i+=2){
    int c=factor[i]+256*factor[i+1];
    if(!c)continue;
    auto s=_mm256_set1_epi16((short)c);
    auto a=_mm256_loadu_si256((const __m256i*)(bank+i*size+j+j));
    auto b=_mm256_loadu_si256((const __m256i*)(bank+i*size+j+j+32));
    l=_mm256_add_epi16(l,_mm256_maddubs_epi16(a,s));
    r=_mm256_add_epi16(r,_mm256_maddubs_epi16(b,s));
   }
   _mm256_storeu_si256((__m256i*)(row+j),_mm256_packus_epi16(mod13(l),mod13(r)));
  }
  return;
 }
#endif
 // Ordinary path for pivot rows. The final normalized pivot need not be stored in the same matrix.
 for(int j=0;j<size;j+=32){
  int vals[32];
  for(int h=0;h<32;h++)vals[h]=row[j+h];
  for(int i=0;i<count;++i)if(factor[i]){
   const U* p=bank+(i/2)*2*size+2*j+i%2;
   for(int h=0;h<32;h++)vals[h]+=factor[i]*p[2*(h%8)+(h/8%2)*32+h/16*16];
  }
  for(int h=0;h<32;h++)row[j+h]=U((vals[h]*scale)%13);
 }
}
static void insert(U* bank,int size,int idx,const U* row){
 U* out=bank+(idx/2)*2*size;
 for(int j=0;j<size;j+=32){
  auto a=_mm256_loadu_si256((const __m256i*)row);
  auto b=_mm256_setzero_si256();
  if(idx&1){b=a;a=_mm256_loadu_si256((const __m256i*)(row-size));}
  _mm256_storeu_si256((__m256i*)(out+j*2),_mm256_unpacklo_epi8(a,b));
  _mm256_storeu_si256((__m256i*)(out+j*2+32),_mm256_unpackhi_epi8(a,b));
  row+=32;
 }
}
struct Profile {vector<int> rows,cols;};
static Profile rank_profile(vector<V>& values,int n,const string&out=""){
 Profile R;
 vector<int> live(values.size());iota(live.begin(),live.end(),0);
 int end=(n+B-1)/B*B;
 // Pad one extra block to keep even the final update in-bounds.
 int tail=int(values[0].size())-n;
 assert(tail>=0);
 int pad=tail?(tail+B-1)/B*B:B;
 for(auto& x:values){
  assert(x.size()==n+tail);
  x.resize(end+pad);
  if(tail){move_backward(x.begin()+n,x.begin()+n+tail,x.begin()+end+tail);fill(x.begin()+n,x.begin()+end,0);}
 }
 for(int start=0;start<end;start+=B){
  const int stop=start+B,size=end-stop+pad;
  vector<int> rest;
  vector<array<U,B>> factors;
  vector<int> pc;
  vector<V> part;
  V piv(B*size),bank(B*size);
  int r=0;
  for(int i:live){
   int a[B];
   for(int j=0;j<B;j++)a[j]=values[i][start+j];
   array<U,B> coeff{};
   for(int t=0;t<r;t++){
    int c=(13-a[pc[t]]%13)%13;coeff[t]=U(c);
    if(!c)continue;
    for(int j=pc[t];j<B;++j)a[j]+=c*part[t][j];
   }
   int j=0;
   while(j<B&&a[j]%13==0)++j;
   if(j==B){rest.push_back(i);factors.push_back(coeff);continue;}
   assert(start+j<n);
   int scale=iv(a[j]%13);
   R.rows.push_back(i);R.cols.push_back(start+j);pc.push_back(j);
   V p(B);
   for(int k=j;k<B;k++)p[k]=U((a[k]*scale)%13);
   part.push_back(move(p));
   U* tmp=piv.data()+r*size;
   copy(values[i].begin()+stop,values[i].end(),tmp);
   update(tmp,coeff.data(),bank.data(),size,r,scale);
   insert(bank.data(),size,r,tmp);
   if(tail){
    copy(part.back().begin(),part.back().end(),values[i].begin()+start);
    copy(tmp,tmp+size,values[i].begin()+stop);
   }
   ++r;
  }
  if(r){
   for(size_t j=0;j<rest.size();j++)
    update(values[rest[j]].data()+stop,factors[j].data(),bank.data(),size,r,1);
  }
  live.swap(rest);
 }
 if(tail){
  ofstream f(out,ios::binary);
  for(int i:live)f.write((const char*)values[i].data()+end,tail);
  f.close();assert(f);
  // Save exact solutions only for a batch whose entire residual is zero.
  bool consistent=true;
  for(int i:live)for(int j=0;j<tail;j++)if(values[i][end+j])consistent=false;
  if(consistent){
   assert(tail<=2048&&n<1000000);
   V sol(n*tail);
   for(int h=int(R.rows.size())-1;h>=0;h--){
    const V& row=values[R.rows[h]];
    auto x=sol.data()+tail*R.cols[h];assert(row[R.cols[h]]==1);
    vector<int> t(tail);
    for(int j=0;j<tail;j++)t[j]=row[end+j];
    for(int i=h+1;i<int(R.rows.size());i++){
     int u=R.cols[i],c=row[u];
     if(!c)continue;
     auto y=sol.data()+tail*u;
     for(int j=0;j<tail;j++)t[j]+=(13-c)*y[j];
    }
    for(int j=0;j<tail;j++)x[j]=t[j]%13;
   }
   ofstream a(out+".sol",ios::binary);
   a.write((const char*)sol.data(),sol.size());a.close();assert(a);
  }
 }
 return R;
}
static int plain(vector<V> A){
 int n=int(A[0].size()),r=0;
 for(int i=0;i<n;i++){
  int k=r;
  while(k<A.size()&&!A[k][i])++k;
  if(k==A.size())continue;
  swap(A[k],A[r]);
  for(int h=r+1;h<A.size();h++)if(A[h][i]){
   int c=13-A[h][i]*iv(A[r][i])%13;
   for(int l=i;l<n;l++)A[h][l]=U((A[h][l]+c*A[r][l])%13);
  }
  ++r;
 }
 return r;
}
static void test(){
 for(int n:{1,37,95,96,99,211,314}){
  vector<V> A(n+5,V(n));
  for(int k=0;k<n;++k)for(int j=0;j<n;j++)if(k%9&&j%12)A[k][j]=rand()%13;
  for(int j=0;j<n;j++)A[n][j]=(A[1][j]+A[4][j])%13;
  auto C=A;
  auto R=rank_profile(C,n);
  assert(plain(A)==R.rows.size());
  vector<V> U;
  for(int i:R.rows){
   V a;for(int j:R.cols)a.push_back(A[i][j]);
   U.push_back(a);
  }
  if(!U.empty())assert(plain(U)==U.size());
 }
}
int main(int argc,char** argv){
 test();
 if(argc==1){cout<<"rank tests passed"<<endl;return 0;}
 assert(argc>=4);
 string b=argv[1];
 int p=atoi(argv[2]),q=atoi(argv[3]);
 assert(p>=0&&p<13&&q>=0&&q<13);
 ifstream f(b+".lookup",ios::binary),g(b+".hankel",ios::binary);
 int32_t sizes[4];f.read((char*)sizes,sizeof(sizes));
 int m=sizes[0],n=sizes[1],l=sizes[2],length=sizes[3];
 assert(f&&m==7269&&n==7266&&l>120000&&l<130000&&length<30000000);
 vector<int32_t> rows(m),cols(n),w(m),y(n),key(l),wt(l);
 for(auto *v:{&rows,&cols,&w,&y,&key,&wt})f.read((char*)v->data(),v->size()*4);
 assert(f&&f.peek()==EOF);
 V tab(length,255);
 for(int i=0;i<l;i++){
  int d=wt[i]-51;
  assert(d>=0&&d%2==0&&key[i]>=0&&key[i]<length);
  int x=0,t=1;
  for(int a=0;a<=d/4;a++){
   int u=g.get();assert(0<=u&&u<13);
   int v=1;for(int j=0;j<d/2-2*a;j++)v=v*p%13;
   x=(x+t*v*u)%13;t=t*q%13;
  }
  tab[key[i]]=U(x);
 }
 assert(g.peek()==EOF);
 vector<V> A(m,V(n));
 for(int i=0;i<m;i++)for(int j=0;j<n;j++){
  int d=w[i]+y[j];
  assert(d%2==1);
  if(d>=51){int t=rows[i]+cols[j];assert(t>=0&&t<length&&tab[t]<13);A[i][j]=tab[t];}
 }
 if(argc>5){
  ifstream in(argv[5],ios::binary);
  int32_t tail;in.read((char*)&tail,4);assert(in&&tail>0&&tail<=2048);
  for(auto& r:A){
   r.resize(n+tail);in.read((char*)r.data()+n,tail);assert(in);
   assert(*max_element(r.begin()+n,r.end())<13);
  }
  assert(in.peek()==EOF);
 }
 auto R=rank_profile(A,n,argc>5?string(argv[5])+".red":"");
 long long d=-51LL*int(R.rows.size());
 for(int i:R.rows)d+=w[i];
 for(int j:R.cols)d+=y[j];
 assert(d>=0&&d%2==0);
 cout<<"p "<<p<<" q "<<q<<" rank "<<R.rows.size()<<" right kernel "<<n-R.cols.size()<<" left kernel "<<m-R.rows.size()
     <<" degree bound "<<d/4<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 if(argc>4){
  ofstream out(argv[4]);
  for(size_t j=0;j<R.rows.size();j++)out<<R.rows[j]<<" "<<R.cols[j]<<"\n";
  assert(out);
 }
}

