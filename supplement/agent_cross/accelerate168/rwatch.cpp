#include "vnni168.hpp"
#include <fstream>
#include <iostream>
#include <array>
using Row=vector<Byte>;
using Mat=vector<Row>;
struct Info{
 int n,m,rhs,shift,D,degree,wdeg,numer;
 vector<int> pivot,rw,cw;
 Info(const string&name){
  ifstream f(name);f>>n>>m>>rhs>>shift>>D;
  assert(f&&n>0&&n<=8192&&m>=n&&m<=16384&&rhs==7&&D>0&&D<512&&shift>=0&&shift<13);
  pivot.resize(n);rw.resize(n+rhs);cw.resize(m);
  for(auto&k:pivot){f>>k;assert(0<=k&&k<m);}
  sort(pivot.begin(),pivot.end());assert(adjacent_find(pivot.begin(),pivot.end())==pivot.end());
  for(auto&k:cw){f>>k;assert(0<=k&&k<=D);}
  for(auto&k:rw){f>>k;assert(0<=k&&k<=D);}
  assert(f&&is_sorted(cw.begin(),cw.end())&&is_sorted(rw.begin(),rw.begin()+n));
  int junk;assert(!(f>>junk)&&f.eof());
  int z=0;
  for(int i=0;i<n;i++)z+=rw[i]-cw[pivot[i]];
  assert(z>=0);
  degree=z/2;wdeg=*max_element(rw.begin()+n,rw.end());
  numer=(z+wdeg-rw[0])/2;
  printf("n=%d m=%d rhs=%d shift=%d maxweight=%d det<=%d numerator<=%d\n",n,m,rhs,shift,D,degree,numer);
 }
 int width(int w)const{return int(upper_bound(cw.begin(),cw.end(),w)-cw.begin());}
};
void add16(uint16_t*x,const Byte*y,int n,int c){
 auto z=_mm256_set1_epi16(short(c));
 for(int i=0;i<n;i+=16){
  auto a=_mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i*)(y+i)));
  auto b=_mm256_loadu_si256((const __m256i*)(x+i));
  _mm256_storeu_si256((__m256i*)(x+i),_mm256_add_epi16(b,_mm256_mullo_epi16(z,a)));
 }
}
void invert(const Mat&C,Packed&out,bool transpose){
 int n=int(C.size()),d=(n+15)&~15;
 vector<vector<uint16_t>> A(n,vector<uint16_t>(2*d));
 for(int i=0;i<n;i++){
  for(int j=0;j<n;j++)A[i][j]=C[i][j];
  A[i][d+i]=1;
 }
 for(int i=0;i<out.blocks;i++)out.init(i,0,0,n);
 Row row(2*d);int det=1,inv[]={0,1,7,9,10,8,11,2,5,3,4,6,12};
 for(int j=0;j<n;j++){
  if(!(j%400))for(auto&v:A)for(auto&x:v)x%=13;
  int i=j;while(i<n&&A[i][j]%13==0)i++;
  if(i==n){fprintf(stderr,"pivot failed at %d\n",j);exit(3);}
  if(i!=j){swap(A[i],A[j]);det=13-det;}
  int q=A[j][j]%13;det=det*q%13;
  for(int l=0;l<2*d;l++)row[l]=Byte(A[j][l]=uint16_t((A[j][l]%13)*inv[q]%13));
  for(int k=0;k<n;k++)if(k!=j)if(int c=A[k][j]%13)add16(A[k].data(),row.data(),2*d,13-c);
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  assert(A[i][j]%13==int(i==j));
  out.put(transpose?i:j,0,transpose?j:i,Byte(A[i][j+d]%13));
 }
 printf("det at center (sorted pivots) %d\n",det);
}
// Direct binomial translation is used for verification. The probe uses
// repeated unit translation, so the search and verification are independent.
void translate(Mat&x,int B,bool binomial){
 int d=int(x.size())-1,m=int(x[0].size());
 if(!B)return;
 assert(m%32==0);
 if(binomial){
  vector<int> bin(d+1);bin[0]=1;
  vector<vector<uint16_t>> y(d+1,vector<uint16_t>(m));
  assert(d<=255);
  for(int j=0;j<=d;j++){
   int pow=1;
   for(int i=j;i>=0;i--){
    int a=bin[i]*pow%13;
    if(a)add16(y[i].data(),x[j].data(),m,a);
    pow=pow*B%13;
   }
   for(int i=d;i>0;i--)bin[i]=(bin[i]+bin[i-1])%13;
  }
  for(int i=0;i<=d;i++)for(int j=0;j<m;j++)x[i][j]=Byte(y[i][j]%13);
  return;
 }
 auto p=_mm256_set1_epi8(13);
 for(int pass=0;pass<B;pass++)for(int i=0;i<d;i++)for(int j=d-1;j>=i;j--)for(int k=0;k<m;k+=32){
  auto v=(__m256i*)(x[j].data()+k);const auto w=(const __m256i*)(x[j+1].data()+k);
  auto a=_mm256_add_epi8(_mm256_loadu_si256(v),_mm256_loadu_si256(w));
  _mm256_storeu_si256(v,_mm256_min_epu8(a,_mm256_sub_epi8(a,p)));
 }
}
struct Engine:Info{
 Packed op,iv;
 vector<Mat> goals;
 Engine(const string&meta,const string&bin,bool rev):Info(meta),
     op(rev?n:m,n,D/2),iv(n,n,0){
  vector<int> sub;
  for(int j:pivot)sub.push_back(cw[j]);
  for(int j=0;j<op.blocks;j++)for(int d=0;d<=op.D;d++){
   if(rev){
    int wt=rw[min(n,16*j+16)-1]-2*d;
    int hi=int(upper_bound(sub.begin(),sub.end(),wt)-sub.begin());
    op.init(j,d,0,hi);
   }else{
    int wt=cw[16*j]+2*d;
    int lo=int(lower_bound(rw.begin(),rw.begin()+n,wt)-rw.begin());
    op.init(j,d,lo,n);
   }
  }
  printf("packed bytes %zu\n",op.size());
  Mat C(n,Row(n));FILE*f=fopen(bin.c_str(),"rb");assert(f);
  for(int i=0;i<n+rhs;i++){
   int deg=rw[i]/2;
   Mat x(deg+1,Row((m+31)&~31));
   for(int j=0;j<=deg;j++){
    int len=width(rw[i]-2*j);
    assert(fread(x[j].data(),1,len,f)==size_t(len));
    for(int l=0;l<len;l++)assert(x[j][l]<13);
   }
   translate(x,shift,!rev);
   if(i>=n){
    if(rev)for(auto&v:x){
     for(int j=0;j<n;j++)v[j]=v[pivot[j]]; // pivot[j] >= j
     v.resize(n);
    }
    goals.push_back(move(x));continue;
   }
   for(int j=0;j<n;j++)C[i][j]=x[0][pivot[j]];
   for(int k=0;k<=deg;k++){
    if(rev){
     int lim=int(upper_bound(sub.begin(),sub.end(),rw[i]-2*k)-sub.begin());
     for(int j=0;j<lim;j++){
      int z=x[k][pivot[j]];op.put(i,k,j,Byte(z?13-z:0));
     }
    }else{
     int lim=width(rw[i]-2*k);
     for(int j=0;j<lim;j++){
      int z=x[k][j];op.put(j,k,i,Byte(z?13-z:0));
     }
    }
   }
  }
  assert(fgetc(f)==EOF&&fclose(f)==0);
  invert(C,iv,rev);
  printf("loaded %.3f\n",seconds());
 }
};
template<int R> void setFrame(Frame<R>& x,Accum<R>& y,int n,const vector<int>*p=nullptr){
 // The final group may have up to three unused bytes. Keep those zero.
 for(int j=0;j<n;j++)for(int i=0;i<R;i++){
  int v=y.at(p?(*p)[j]:j,i);assert(v>=0);
  x.set(j,i,v%13);
 }
}
template<int R> void clear(Accum<R>& y){fill(y.a.begin(),y.a.end(),0);}
template<int R> void checkzero(Accum<R>& y,int n,int k){
 for(int j=0;j<n;j++)for(int i=0;i<R;i++){
  int u=y.at(j,i);assert(u>=0);
  if(u%13){fprintf(stderr,"nonzero identity term=%d variable=%d column=%d residue=%d\n",k,i,j,u%13);exit(4);}
 }
}
void progress(int k,double start,int first){
 if((k%500==499)||(k<first+300&&k%50==49))
  printf("%d elapsed %.3fs %.3f ms/term\n",k+1,seconds(),1000*(seconds()-start)/(k+1-first));
}

// Probe argument 0 or larger means a canonical column. Negative selects
// a reproducible pseudorandom column with seed -z.
template<int R,int T> void probe(Engine& e,const string&name,int terms,int*spec){
 int n=e.n,d=e.op.D,D=max(d,e.wdeg/2);
 assert(terms>0&&D<4096);
 vector<Frame<R>> ring(D+T+1,Frame<R>(n));
 auto item=[&](int i)->Frame<R>& {return ring[(i+int(ring.size()))%int(ring.size())];};
 vector<Accum<R>> work(T,Accum<R>(n));
 vector<const Frame<R>*> ptr(D+T+1,nullptr);
 Frame<R> rhs(n);
 Accum<R> z(n);
 vector<int> header={0x175544,1,n,e.m,e.shift,terms,R,D,T};
 for(int q=0;q<R;q++)header.push_back(spec[q]);
 int first=0;
 auto checkpoint=name+".state",tmpname=checkpoint+".tmp";
 auto old=fopen(checkpoint.c_str(),"rb");
 if(old){
  vector<int> h(header.size());
  assert(fread(h.data(),sizeof(int),h.size(),old)==h.size());
  first=h[5];h[5]=terms;assert(h==header&&first>0&&first<=terms);
  for(auto&x:ring)assert(fread(x.a.data(),sizeof(U32),x.a.size(),old)==x.a.size());
  assert(fgetc(old)==EOF&&fclose(old)==0);
 }else{assert(GetFileAttributesA(name.c_str())==INVALID_FILE_ATTRIBUTES);}
 FILE*out=fopen(name.c_str(),first?"rb+":"wb+");assert(out);
 if(first){
  assert(fseek(out,0,SEEK_END)==0&&ftell(out)>=long(first*7*R));
  assert(fseek(out,long(first*7*R),SEEK_SET)==0);
 }
 auto save=[&](int k){
  assert(fflush(out)==0);
  FILE*f=fopen(tmpname.c_str(),"wb");assert(f);header[5]=k;
  assert(fwrite(header.data(),sizeof(int),header.size(),f)==header.size());
  for(auto&x:ring)assert(fwrite(x.a.data(),sizeof(U32),x.a.size(),f)==x.a.size());
  assert(fclose(f)==0&&MoveFileExA(tmpname.c_str(),checkpoint.c_str(),MOVEFILE_REPLACE_EXISTING));
 };
 printf("probe size=%d block=%d begin=%d end=%d\n",R,T,first,terms);
 double t0=seconds();
 for(int k=first;k<terms;k+=T){
  for(int j=1;j<=d;j++)ptr[j]=&item(k-j);
  for(auto&y:work)clear(y);
  e.op.apply<R,T>(work.data(),ptr.data(),T,min(k+T-1,d));
  int done=min(k+T,terms);
  for(int pos=k;pos<done;pos++){
   auto& y=work[pos-k];
   for(int j=1;j<T;j++)ptr[j]=&item(pos-j);
   e.op.apply<R,1>(&y,ptr.data(),1,min({d,pos,T-1}));
   if(!pos){
    for(int q=0;q<R;q++){
     int m=spec[q];assert(m<n&&m>INT_MIN);
     U32 seed=U32(-m);
     for(int i=0;i<n;i++){
      seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
      y.at(i,q)=m<0?int(seed%13):int(i==m);
     }
    }
   }
   setFrame(rhs,y,n);
   clear(z);ptr[0]=&rhs;e.iv.apply<R,1>(&z,ptr.data(),0,0);
   setFrame(item(pos),z,n);
   if(pos==first||pos==terms-1||pos%1024==511){
    ptr[0]=&item(pos);e.op.apply<R,1>(&y,ptr.data(),0,0);checkzero(y,n,pos);
   }
   Byte data[7*R];
   for(int i=0;i<7;i++){
    int sum[R]={};
    for(int j=0;j<int(e.goals[i].size())&&j<=pos;j++){
     auto&v=item(pos-j);auto&a=e.goals[i][j];
     for(int l=0;l<n;l++){
      int u=a[l];
      for(int q=0;q<R;q++)sum[q]+=v.at(l,q)*u;
     }
    }
    for(int q=0;q<R;q++)data[i*R+q]=Byte(sum[q]%13);
   }
   assert(fwrite(data,1,sizeof(data),out)==sizeof(data));
   progress(pos,t0,first);
  }
  if(done==terms||done/2048>k/2048)save(done);
 }
 assert(fclose(out)==0);
 printf("probe complete %d %.4f seconds\n",terms,seconds());
}

#include "watch.hpp"
Row repair_factor(const vector<Frame<7>>&tail,int row,int n,int d,int budget){
 // Find the first dependence among columns of the block Hankel matrix.
 // Column j consists of the d full vectors tail[j],...,tail[j+d-1].
 // At most 'budget' previously independent scalar rows are retained.
 vector<pair<int,int>> pivots;
 int inv[]={0,1,7,9,10,8,11,2,5,3,4,6,12};
 for(int h=0;h<=budget;h++){
  vector<vector<int>> A(h,vector<int>(h+1));
  for(int i=0;i<h;i++)for(int j=0;j<=h;j++)A[i][j]=tail[pivots[i].first+j].at(pivots[i].second,row);
  // Solve M[0:h] x = -M[h] on the pivots, with highest coefficient 1.
  for(int j=0;j<h;j++){
   int k=j;while(k<h&&!A[k][j])k++;assert(k<h);
   swap(A[k],A[j]);int v=inv[A[j][j]];
   for(int l=j;l<=h;l++)A[j][l]=A[j][l]*v%13;
   for(int i=0;i<h;i++)if(i!=j&&A[i][j]){
    int zz=13-A[i][j];
    for(int l=j;l<=h;l++)A[i][l]=(A[i][l]+zz*A[j][l])%13;
   }
  }
  Row k(h+1);k[0]=1;
  for(int i=0;i<h;i++)k[h-i]=Byte((13-A[i][h])%13);
  for(int t=0;t<d&&int(pivots.size())==h;t++)for(int j=0;j<n;j++){
   int val=tail[t+h].at(j,row);
   for(int l=1;l<=h;l++)if(k[l])val+=k[l]*tail[t+h-l].at(j,row);
   if(val%13){pivots.emplace_back(t,j);break;}
  }
  if(int(pivots.size())==h)return k;
 }
 fprintf(stderr,"tail correction exceeds budget for target=%d next_probe=%d\n",row,pivots.front().second);exit(5);
}
void save_corrected(const Mat&fac,const vector<Frame<7>>&tail,int n,int d,int budget,const string&output){
 vector<Row> factors;
 for(int i=0;i<7;i++){
  auto k=repair_factor(tail,i,n,d,budget);
  printf("factor[%d] (ascending s)",i);for(int x:k)printf(" %d",x);printf("\n");
  factors.push_back(move(k));
 }
 watch.finish(tail,factors);
 Mat corrected(14);int width=int(fac[0].size());
 for(int i=0;i<14;i++){
  Row unit={1};auto& k=i==1?unit:factors[i==0?0:(i>=8?i-7:i-1)];
  vector<int> tmp(fac[i].size()+k.size()-1);
  for(int j=0;j<int(fac[i].size());j++)if(fac[i][j])for(int l=0;l<int(k.size());l++)tmp[j+l]+=k[l]*fac[i][j];
  while(!tmp.empty()&&tmp.back()%13==0)tmp.pop_back();
  assert(i>=8||!tmp.empty());
  int scalar=1;
  if(i==0)while(scalar*(tmp.back()%13)%13!=1)scalar++;
  for(int z:tmp)corrected[i].push_back(Byte(scalar*z%13));
  width=max(width,int(corrected[i].size()));
 }
 assert(GetFileAttributesA(output.c_str())==INVALID_FILE_ATTRIBUTES);
 FILE*out=fopen(output.c_str(),"wb");assert(out);
 for(auto&f:corrected){
  f.resize(width);
  assert(fwrite(f.data(),1,width,out)==size_t(width));
 }
 assert(fclose(out)==0);
 printf("corrected coefficients %s width %d, auxiliary second polynomial unchanged\n",output.c_str(),width);
}

string modulus_name,residue_name;
void verify(Engine& e,const string&name,int extra,int limit,int budget=0,const string&output=""){
 bool repair=!output.empty();assert(budget>=0&&budget<=192);
 assert(extra>=-1&&extra<2000000&&limit>=0&&limit<2000000);
 if(repair)assert(GetFileAttributesA(output.c_str())==INVALID_FILE_ATTRIBUTES);
 constexpr int R=7;
 FILE*f=fopen(name.c_str(),"rb");assert(f);
 assert(fseek(f,0,SEEK_END)==0);long len=ftell(f);assert(len>0&&len%14==0&&len<50000000);
 rewind(f);
 int count=int(len/14);
 Mat fac(14,Row(count));int mx=0;
 for(int i=0;i<14;i++){
  assert(fread(fac[i].data(),1,count,f)==size_t(count));
  for(int k=0;k<count;k++){
   Byte v=fac[i][k];assert(v<13);
   if(v&&i!=1)mx=max(mx,k);
  }
 }
 assert(fgetc(f)==EOF&&fclose(f)==0);
 assert(fac[0][0]);
 for(int i=2;i<8;i++)assert(any_of(fac[i].begin(),fac[i].end(),[](int a){return !!a;}));
 int n=e.n,m=e.m,d=e.op.D;
 if(extra<0)extra=d;
 int last=mx+extra,top=max(last+d,mx+e.wdeg/2);
 if(limit>0)top=min(top,limit-1);
 vector<Frame<7>> tail;
 watch.init(n,last,budget,modulus_name,residue_name);
 if(repair){assert(limit==0&&last>=mx+e.wdeg/2);top=last+d+budget;tail.reserve(d+budget);}
 printf("factors count=%d degree=%d max solution degree=%d check through=%d\n",count,mx,last,top);
 vector<Frame<R>> ring(d+1,Frame<R>(n));
 vector<const Frame<R>*> ptr(d+1,nullptr);
 Accum<R> y(m),z(n);Frame<R> rhs(n);
 vector<int> a(m);
 auto t0=seconds();
 for(int k=0;k<=top;k++){
  clear(y);
  for(int j=1;j<=min(k,d);j++)ptr[j]=&ring[(k+d+1-j)%(d+1)];
  e.op.apply<R,1>(&y,ptr.data(),1,min(k,d));
  for(int i=0;i<R;i++){
   fill(a.begin(),a.end(),0);
   auto add=[&](int v,int h,bool neg){
    auto&g=e.goals[v];
    for(int j=max(0,k-mx);j<=k&&j<int(g.size());j++){
     int r=fac[h][k-j];
     if(!r)continue;
     if(neg)r=13-r;
     for(int l=0;l<m;l++)a[l]+=r*g[j][l];
    }
   };
   if(i==0)add(0,0,false);
   else {add(i,i+1,false);add(0,i+7,true);}
   for(int l=0;l<m;l++)y.at(l,i)+=a[l];
  }
  if(k>last&&!repair){
   for(int j=0;j<n;j++)for(int i=0;i<R;i++)if(y.at(e.pivot[j],i)%13!=0){
    // The useful probe is a coordinate of the would-be next multiplier,
    // not a coordinate of the right side before multiplying by B(0)^-1.
    setFrame(rhs,y,n,&e.pivot);clear(z);ptr[0]=&rhs;
    e.iv.apply<R,1>(&z,ptr.data(),0,0);
    for(int h=0;h<n;h++)if(z.at(h,i)%13){
     fprintf(stderr,"tail failure k=%d target=%d next_probe=%d\n",k,i,h);exit(5);
    }
    assert(false);
   }
   fill(ring[k%(d+1)].a.begin(),ring[k%(d+1)].a.end(),0);
  }else{
   setFrame(rhs,y,n,&e.pivot);
   clear(z);ptr[0]=&rhs;
   e.iv.apply<R,1>(&z,ptr.data(),0,0);
   auto&v=ring[k%(d+1)];setFrame(v,z,n);
   ptr[0]=&v;e.op.apply<R,1>(&y,ptr.data(),0,0);
  }
  checkzero(y,m,k);
  if(repair&&k>last)tail.push_back(ring[k%(d+1)]);
  if(k<=last)watch.record(ring[k%(d+1)]);
  progress(k,t0,0);
 }
 if(top<max(last+d,mx+e.wdeg/2)){
  printf("partial check only, %d coefficients %.3fs\n",top+1,seconds());return;
 }
 if(repair)save_corrected(fac,tail,n,d,budget,output);
 printf("VERIFIED 7 identities on all %d columns through coefficient %d, %.3fs\n",m,top,seconds());
}

int main(int argc,char**argv){
 startup();
 if(argc!=9||string(argv[1])!="repair"){
  fprintf(stderr,"repair META BIN COEFF OUTPUT BUDGET MODULUS RESIDUE\n");return 1;
 }
 modulus_name=argv[7];residue_name=argv[8];
 Engine e(argv[2],argv[3],false);
 verify(e,argv[4],-1,0,stoi(argv[6]),argv[5]);
 return 0;
}
