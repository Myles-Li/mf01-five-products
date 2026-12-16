"""Filtered finite projections onto b, d-2z^4 for all ordinary systems.
Use --one for a single order. The default repeats with the two weight-one
indeterminates swapped. Does not require any saved rank logs.
"""
from ordinary27_closed import data,norm,write13,nmod_mpoly_ctx
from lastgate import run
from pathlib import Path
import argparse
if not __debug__:raise RuntimeError("enable assertions")
def top(k,t,extra):
 T,F,P,H,G,R=data(k)
 U=nmod_mpoly_ctx.get(tuple("zaceg"),13)
 z,a,c,e,g=U.gens()
 v=[*F.values()]
 if t is not None:v.append(T.gens()[6]*norm(k,t,T,H))
 if extra:v.extend((G,R))
 return [f.compose(z,a,0*z,c,2*z**4,e,g)for f in v]
def rank(k,t,extra,reverse):
 h=top(k,t,extra)
 if reverse:
  z,a,c,e,g=h[0].context().gens()
  h=[f.compose(a,z,c,e,g)for f in reversed(h)]
 tag=f"tmp/bd_{k}_{t}_{int(extra)}_{int(reverse)}"
 write13(tag+".txt",h,(1,1,3,5,6))
 s=run(tag+".txt",(1,3,5,6),52,1,exe="frobrank")
 Path(tag+".log").write_text(s,encoding="ascii")
 values={int(line.split()[0]):int(line.split()[2])for line in s.splitlines()if "dim_bound" in line}
 assert set(values)==set(range(53))
 profile=tuple(values[i]for i in range(53))
 counts={(False,False):(9005,404,46),(False,True):(8693,401,45),(True,True):(4177,232,37)}
 expected=counts[t is not None,extra]
 assert (sum(profile),max(profile),max(i for i,d in enumerate(profile)if d))==expected
 assert not any(profile[-6:])
 if t is None and extra:
  assert tuple(sum(profile[i::2])for i in range(2))==(4349,4344)
  assert tuple(sum(profile[i::4])for i in range(4))==(2181,2164,2168,2180)
 return profile
def check(both=True):
 for extra,times in [(False,[None]),(True,[None]),(True,[0,2])]:
  prev=None
  for k in (1,2,3):
   for t in times:
    h=rank(k,t,extra,False)
    if both:assert h==rank(k,t,extra,True)
    if prev is not None:assert h==prev
    prev=h
    print("k",k,"t",t,"cuts",extra,"both orders",both,"sum",sum(h),flush=True)
  print("profile",prev,flush=True)
if __name__=="__main__":
 parser=argparse.ArgumentParser()
 parser.add_argument("--one",action="store_true")
 check(not parser.parse_args().one)

