"""k=1. Fixed z,a,b,d, z nonzero. No normalization or open-filter assumptions."""
import sys,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__:raise RuntimeError("enable assertions")
from verify_ordinary27_zero import *
from ordinary27_actions import mons
T,F,L,J,E,q,P=data_gen(1)
z,a,b,c,d,e,g=T.gens()
W=(3,5,6)
def deg(m):return sum(i*j for i,j in zip(m,W))
def p(m):return c**m[0]*e**m[1]*g**m[2]
def plan(N,F):
 rows={};B=[];R=[]
 for k in range(N+1):
  M=mons(W,k)
  arr=[p(m)*f for j,f in F.items() for m in mons(W,k-j)]
  if not arr:
   B+=list(M)
   continue
  new={}
  for x in arr:
   u={}
   for h,t in x.to_dict().items():
    m=(h[3],h[5],h[6])
    u.setdefault(m,{})[h[:3]+(0,h[4],0,0)]=t
   r={m:T.from_dict(cf) for m,cf in u.items()}
   for m0 in (*new,*sorted(rows,key=lambda m:-deg(m))):
    cf=r.get(m0)
    if cf:
     for m,q in rows.get(m0,new.get(m0)).items():
      r[m]=r.get(m,0*z)-cf*q
   for m0 in M:
    cf=r.get(m0)
    if cf:
     assert cf.is_constant() and not any(r.get(m)for m in rows)
     new[m0]={m:f/cf for m,f in r.items()if f}
     break
   else:
    if any(r.values()):
     assert all(m in B for m,t in r.items()if t)
     R.append((k,r))
  B.extend(m for m in M if m not in new)
  rows.update(new)
 b0=sorted(B,key=lambda m:-deg(m))
 Q=[(w,[f.get(m,0*z)for m in b0])for w,f in R]
 return b0,Q
B,Q=plan(30,F)
assert len(B)==23 and max(map(deg,B))==21
assert [k for k,_ in Q[:9]]==[24,25,25,27,27,28,28,28,29]

from itertools import combinations
from functools import lru_cache
@lru_cache(None)
def det(ri,ci):
 if len(ri)==1:return Q[ri[0]][1][ci[0]]
 return sum(((-1)**j*Q[ri[0]][1][v]*det(ri[1:],ci[:j]+ci[j+1:])for j,v in enumerate(ci)),0*z)

cols=list(map(deg,B))

def iterx(rank,n,m,cap):
 for i in combinations(range(n),rank):
  r=sum(Q[t][0] for t in i)
  for j in combinations(range(m),rank):
   w=r-sum(cols[t]for t in j)
   if w>cap:continue
   p=det(i,j)
   if p:
    assert all(not k[3]and not k[5]and not k[6] and k[0]+k[1]+2*k[2]+4*k[4]==w for k in p.monoms())
    yield p
def emit(rank,n,m,cap):
 S=nmod_mpoly_ctx.get(('z','a','b','d'),13)
 src=(0,1,2,4)
 fs=[]
 for x in iterx(rank,n,m,cap):
  y=S.from_dict({tuple(k[j] for j in src):u for k,u in x.to_dict().items()})
  fs.append(y)
 assert len(fs)==116 and sum(map(len,fs))==316231
 return fs
def check(run=False):
 path=here/'raw23.txt'
 log=here/'raw23.log'
 old=path.read_bytes()if path.exists()else None
 write13(str(path),emit(6,9,8,49),(1,1,2,4))
 assert old is None or old==path.read_bytes()
 if run:
  cmd=[str(here.parent/'tmp'/'shift13.exe'),str(path),'3','52','1','124','3']
  out=subprocess.check_output(cmd,text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
  log.write_text(out,encoding="ascii")
 lines=log.read_text(encoding='ascii').splitlines()
 assert lines[-1]=='unit at weight 52'
 print(lines[-1])
if __name__=='__main__':check(sys.argv[1:]==['run'])
