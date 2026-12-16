"""Inner quartic in local low endpoint coordinates. Parameter T has weight 13."""
from flint import ctx,nmod_mpoly_ctx
from pathlib import Path
import os,sys,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_ordinary27_zero import root,conv
R=nmod_mpoly_ctx.get(('a','p','b','c','v','T'),13)
a,p,b,c,v,T=R.gens();o=0*a
P=[a**0,4*a,6*a*a+p,4*a**3+b+2*p*a,a**4+p*a*a+a*b+c,v]
Y=root(P+7*[o]+[-T*g for g in P[:3]],15)
f,w,g,h,j,k=[conv(Y,Y,i)+(T*P[i-13]if i<=18 else 0)for i in range(16,22)]
assert not (h-10*b*f+a*g)%v
L=(h-10*b*f+a*g)//v
def write0(weights,generators,name):
 with Path(__file__).with_name(name).open('w',encoding='ascii') as fh:
  print(13,len(generators),file=fh)
  for wt,poly in generators:
   print(wt,len(poly),file=fh)
   for m,e in poly.to_dict().items():
    assert sum(i*y for i,y in zip(weights,m))==wt
    print(*m[1:],int(e),file=fh)
if __name__=='__main__':
 write0((1,2,3,4,5,13),[(14,L),(16,f),(18,g),(20,j),(21,k)],'prim.in')

 with Path(__file__).with_name('prim.w').open('w',encoding='ascii') as fh:
  print(13,34,len(w**2),file=fh)
  for m,x0 in (w**2).to_dict().items():
   assert sum(i*y for i,y in zip((1,2,3,4,5,13),m))==34
   print(*m,int(x0),file=fh)
 if len(sys.argv)>1 and sys.argv[1]=='check':
  from image_actions import actions,data,at,primitive
  name='../agent_cross/primw'
  p0,n,d,V,raw=data(name)
  assert p0==13 and n==6 and d==34 and V[60] and min(t[0]for t in V[60])==11
  Z,A=actions(name,(1,2,3,4,5,13))
  assert len(Z)==30
  h0,m0,U=primitive(Z,A)
  assert h0==m0 and h0.degree()==30
  x0=U[-1]
  val=at(w,m0,U).pow_mod(13,m0)+x0**12*sum(x0**(5-i)*at(q,m0,U).pow_mod(13,m0)for i,q in enumerate(P))
  assert val.gcd(m0)==1
  print('degree-30 action on p, primitive polynomial',m0)
  print('two high endpoint conditions give gcd 1')

