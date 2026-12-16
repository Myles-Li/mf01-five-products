#include "vnni168.hpp"
constexpr int n=1972,d=82;
static unsigned state=6092983;
U32 rng(){state^=state<<13;state^=state>>17;state^=state<<5;return state;}
template<int R,int T>
void run(Packed&P,int samples){
 double t=seconds();
 vector<Frame<R>> ring(d+T+1,Frame<R>(n));
 vector<Accum<R>> out(T,Accum<R>(n));
 auto delayed=[&](int i)->Frame<R>&{return ring[(i+int(ring.size()))%ring.size()];};
 Frame<R> v(n);
 const Frame<R>*src[d+T+1]={};
 const int terms=(d+1)/T*T+samples;
 int chk=0;
 for(int k=0;k<terms;k+=T){
  for(int l=1;l<=d;l++)src[l]=&delayed(k-l);
  for(auto&y:out)fill(y.a.begin(),y.a.end(),0);
  P.apply<R,T>(out.data(),src,T,d);
  for(int q=0;q<T;q++){
   for(int l=1;l<T;l++)src[l]=&delayed(k+q-l);
   P.apply<R,1>(&out[q],src,1,T-1);
   Frame<R>&w=delayed(k+q);
   for(int i=0;i<n;i++)for(int j=0;j<R;j++)
    v.set(i,j,(out[q].at(i,j)+(k+q==0?int(rng()%13):0))%13);
   fill(out[q].a.begin(),out[q].a.end(),0);
   src[0]=&v;P.apply<R,1>(&out[q],src,0,0);
   for(int i=0;i<n;i++)for(int j=0;j<R;j++)w.set(i,j,out[q].at(i,j)%13);
   chk+=w.at(0,0);
  }
  if(k==terms-samples-T)t=seconds();
 }
 auto elapsed=seconds()-t;
 printf("rhs=%d step=%d terms=%d elapsed=%.4f avg=%.4fms est(111100)=%.0fs %.1fGM/s chk=%d\n",R,T,samples,elapsed,elapsed/samples*1000,111100.0*elapsed/samples,P.size()*1e-9*R*samples/elapsed,chk);
}
int main(){
 startup();
 Packed P(n,n,d);
 for(int i=0;i<P.blocks;i++)for(int j=0;j<=d;j++){
  int out=112+52*(16*i)/n;
  int m=clamp((out-2*j-18)*n/124,0,n);
  P.init(i,j,0,j?m:n);
  auto& z=P.tile(i,j);for(auto&v:z.A)v=Byte(rng()%13);
 }
 printf("bytes=%zu setup=%.2f\n",P.size(),seconds());
 run<1,6>(P,192);
 run<1,3>(P,192);
 run<2,3>(P,192);
 run<2,2>(P,192);
 run<7,1>(P,96);
 printf("total=%.3f\n",seconds());
}
