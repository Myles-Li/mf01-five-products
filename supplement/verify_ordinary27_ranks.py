"""Generic ranks on the three p=1 charts; verify_ordinary27_free.py supplies H,G."""
from verify_ordinary27_zero import *
from verify_ordinary27_free import theory
from verify_ordinary27_five import direct
from pathlib import Path
from flint import nmod_poly
import os,ctypes,sys
if not __debug__:raise RuntimeError("enable assertions")
def calc(k,reverse=False,refresh=False):
 T,F,L,J,E,q,P=data_gen(k)
 alt=direct(T,k)[:6];assert list(F.values())==alt
 U=nmod_mpoly_ctx.get(tuple('zabceg'),13)
 z,a,b,c,e,g=U.gens()
 h=[v.compose(z,a,b,c,2*z**4-b*b,e,g)for v in (alt if reverse else list(F.values()))]
 if reverse:h=[v.compose(a,z,b,c,e,g)for v in h[::-1]]
 tag=f'tmp/lzero27_{k}_{int(reverse)}'
 f=Path(tag+'.txt')
 old=f.read_bytes()if f.exists()else None
 write13(str(f),h,(1,1,2,3,5,6))
 assert old is None or old==f.read_bytes()
 if refresh:
  with open(tag+'.log','w')as dest:
   subprocess.run(['tmp/frobrank.exe',str(f),'5','94','1','12356'],stdout=dest,check=True)
 result=Path(tag+'.log').read_text()
 prof={int(l.split()[0]):int(l.split()[2])for l in result.splitlines()if 'dim_bound'in l}
 assert set(prof)==set(range(95)) and 'weight 94 columns 533500' in result
 return [prof[i]for i in range(95)]
def assertions():
 T=nmod_mpoly_ctx.get(('z','a','b'),13)
 z,a,b=T.gens()
 o=0*a;I=a**0
 def pm(v,n,m=9):
  out=[I]
  for _ in range(n):out=prod(out,v,m)
  return out
 def F(v):return -2*pm(v,7)[9]
 def weighted(f,wt,d):assert f and all(sum(x*y for x,y in zip(m,wt))==d for m in f.monoms())
 for m in (8,9):
  f=F(prod(pm([I,-z],m),[I,a,b],9))
  assert f.gcd(z*b*(z*z+a*z+b))==1
  weighted(f,(1,1,2),9)
 fc=F([I,a,b,z])
 assert fc.gcd(z)==1
 weighted(fc,(3,1,2),9)
 fd=F(prod([I,-z],[I,a,b],3))
 l=z*z+a*z+b
 assert not fd%l**2
 f=fd//l**2
 assert f.gcd(z*l)==1
 weighted(f,(1,1,2),5)
 # Any (X-z+e)^2(X+a) has J7=0, identically in e.
 shifted=prod(pm([I,b-z],2,2),[I,a],3)
 assert not F(shifted)
 q=[I,o,b]
 f=F(prod(pm(q,7),[I,a,z],9))
 assert not f%a and (f//a).gcd(a*b*((z-b)**2+b*a*a))==1
 weighted(f//a,(2,1,2),8)
 f=F(prod(pm(q,7),prod([I,-z],[I,a],2),9))
 assert f.gcd(z*b*(z*z+b)*(a*a+b))==1
 weighted(f,(1,1,2),9)
 # Remaining even sextics: test simplicity at the transcendental point by specializing d=-1.
 v=[I,o,I,o,-I,o,b]
 H=root(v,16)
 y=conv(H,H,18)
 assert y==8*b**3+4*b**2+11*b+2 and y.gcd(y.derivative(2))==1
 assert [comb(1+k,2)%13 for k in (1,2,3)]==[1,3,6]
 print("All degrees, co-primalities, shifted-square identity and simplicity checked.")
def count(k):
 # Overall lengths of opposite-sign pairs, with even/odd split half and half.
 m=(13,7,13)[k-1]
 full=[36*m,12*16,16*26]
 if k==1:full.extend([20,8*3,36*13])
 elif k==2:full.append(8*2)
 else:full.append(8)
 l=13 if k==1 else 5
 even=[(i+j)%2 for i in range(13)for j in range(l)if i==0 or j<2]
 res=[sum(full)//2+3*even.count(i)for i in (1,0)]
 print("k",k,"paired",full,"even local",even.count(0),even.count(1),"odd/even total",res)
 return res
if __name__=="__main__":
 assert sys.argv[1:]in ([],["run"])
 if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 H,G=theory()
 assertions()
 for k in (1,2,3):
  lo=count(k)
  prof=calc(k,False,len(sys.argv)>1)
  assert prof==calc(k,True,len(sys.argv)>1)
  assert prof[93:95]==lo
  r=4501-lo[0]
  assert r==4504-lo[1]==(3653,4021,3917)[k-1]
  for i in (0,1):
   rows=[j for j,n in enumerate(G) if j%2==i for _ in range(n)]
   cols=[93-j for j,n in enumerate(G) if j%2!=i for _ in range(n)]
   bound=(sum(cols[:r])-sum(rows[:r]))//4
   assert bound==(35635,37091,36727)[k-1]
  print(k,"rank",r,"upper degree of nonzero minor",bound,flush=True)

