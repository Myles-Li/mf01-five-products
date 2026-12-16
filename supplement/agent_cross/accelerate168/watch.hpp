
// Optional small-modulus recording for saturated coordinate relations.
// Include after the common arithmetic from rsolve.cpp.
struct Watch{
 FILE*out=nullptr;
 int n=0,count=0,depth=0,span=0,budget=0;
 Row mod,power;
 vector<vector<uint16_t>> a;
 void reduce(){for(auto&v:a)for(auto&t:v)t%=13;count=0;}
 void init(int n_,int last,int extra,const string&polynomial,const string&result){
  n=n_;budget=extra;
  ifstream in(polynomial);
  in>>depth;assert(in&&depth>=1&&depth<=512);
  span=((n+3)/4*4*7+15)&~15;
  mod.resize(depth);power.resize(depth);
  for(auto&x:mod){int y;in>>y;assert(in&&0<=y&&y<13);x=Byte(y);}
  assert(mod[0]); // Pi monic, leading 1 omitted, does not divide s
  power[0]=1;a.assign(depth,vector<uint16_t>(span));
  assert(GetFileAttributesA(result.c_str())==INVALID_FILE_ATTRIBUTES);
  out=fopen(result.c_str(),"wb");assert(out);
  int h[5]={0x806992,n,last,depth,budget};
  assert(fwrite(h,sizeof(int),5,out)==5);
  assert(fwrite(mod.data(),1,depth,out)==size_t(depth));
  printf("optional record V mod Pi: degree %d, accumulator bytes %d\n",depth,2*depth*span);
 }
 void record(const Frame<7>&x){
  if(count==400)reduce();
  Row b(span);memcpy(b.data(),x.a.data(),4*x.a.size());
  int r=power.back();
  for(int i=depth-1;i>=0;i--){
   if(power[i])add16(a[i].data(),b.data(),span,power[i]);
   power[i]=Byte(((i?power[i-1]:0)+156-r*mod[i])%13);
  }
  count++;
 }
 void finish(const vector<Frame<7>>&tail,const vector<Row>&factors){
  assert(int(tail.size())>=budget);
  for(auto&f:factors){
   int len=int(f.size());assert(len>0&&len<=budget+1);
   assert(fwrite(&len,sizeof(int),1,out)==1);
   assert(fwrite(f.data(),1,len,out)==size_t(len));
  }
  int m=(n+3)/4*4*7;
  Row b(m);
  for(auto&v:a){
   for(int i=0;i<m;i++)b[i]=Byte(v[i]%13);
   assert(fwrite(b.data(),1,m,out)==size_t(m));
  }
  for(int j=0;j<budget;j++)assert(fwrite(tail[j].a.data(),1,m,out)==size_t(m));
  assert(fclose(out)==0);
 }
} watch;

