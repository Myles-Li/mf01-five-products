"""Boundary-free affine presentations of all three ordinary high-six cases.
Uses the true coefficients of P, with E,Q etc. as in ORDINARY27_CLOSED.md.
"""
from verify_ordinary27_recover import pencil
from verify_ordinary27_zero import root,conv,prod,wt,write13,nmod_mpoly_ctx
from math import comb
from pathlib import Path
from functools import lru_cache
import argparse,subprocess
if not __debug__: raise RuntimeError("enable assertions")
def norm(k,t,T,H):
 z,a,b,c,d,e,g=T.gens()
 m=int(k==3)
 return H[5]-12*m*z**5+t*z*(H[4]-9*m*z**4)
def degree(X,d):
 assert X and all(sum(w*p for w,p in zip(wt,m))==d for m in X.monoms())
@lru_cache(maxsize=1)
def data(k):
 T,F,P,W,C,L,J,E,q,A,B,s,t,K,D=pencil(k)
 z,a,b,c,d,e,g=T.gens()
 H=root(P,16)
 R7=conv(H,H,26)-P[26]
 D14=B[14]-W[7]*B[7]
 K14=A[14]+W[7]*(R7-A[7])
 assert all(not x%z**2 for x in (s[6],K,K14))
 G=(t[6]*K-D*s[6])//z**2
 R=(t[6]*K14-D14*s[6])//z**2
 degree(G,29);degree(R,36)
 # D14 and K14 eliminate the unknown y^7 solution using the actual R7.
 return T,F,P,H,G,R
def system(k,t):
 T,F,P,H,G,R=data(k)
 Y=norm(k,t,T,H)
 return T,[*F.values(),G,R,T.gens()[6]*Y-1]
def verify_normal(k):
 T,F,P,H,G,R=data(k)
 z,a,b,c,d,e,g=T.gens()
 assert F[18].degrees()[6]==3 and F[25].degrees()[6]<=3
 assert F[18].derivative(6).derivative(6).derivative(6)==T.constant(8*6%13)
 assert F[25].degrees()[5]==5
 assert F[25].subs({0:0,1:0,2:0,3:0,4:0,6:0})==12*e**5
 for tt in (0,2):
  Y=norm(k,tt,T,H)
  assert Y.derivative(5)==T.constant(7) and not Y.derivative(6)
  base=Y.subs({5:0})
  def subY(f):
   v=0*z
   for m,u in f.to_dict().items():
    term=T.from_dict({tuple(m[:5])+(3-m[6],0):int(u)})
    v+=term*(2*(e-base))**m[5]
   return v
  C=subY(F[18]);D=subY(F[25])
  assert C.degrees()[5]<=6 and C.subs({5:0})==T.constant(8)
  M=D-D.subs({5:0})*C/8
  assert not M%e
  M=M//e/7
  assert M.degrees()[5]==7 and all(int(v)==1 and sum(m)==7 for m,v in M.to_dict().items()if m[5]==7)
 print(k,"degree and monicity checks, terms of cuts",len(G),len(R),flush=True)

def runs(name,eq,cap,mode,last):
 p=Path("tmp")/(name+".txt")
 ref=p.read_bytes() if p.exists() else None
 write13(str(p),eq,wt)
 assert ref is None or p.read_bytes()==ref
 for exe in ("down13","downcross13"):
  log=Path("tmp")/(name+"_"+exe+".log")
  if mode=="run":
   arg=["tmp/"+exe+".exe",str(p),"6",str(cap),"1","123456","7","eg:0605600"]
   result=subprocess.check_output(arg,text=True)
   log.write_text(result,encoding="ascii")
  lines=log.read_text(encoding="ascii").splitlines()
  print(name,exe,lines[-1],flush=True)
  assert lines[-1]==last
def rank(k,mode):
 T,F,P,H,G,R=data(k)
 z,a,b,c,d,e,g=T.gens()
 if k==1:
  eq=[f.subs({5:0}) for f in F.values()]+[e-z**5]
  runs("e0all",eq,39,mode,"zero monomial exponents z,e,g 13 0 4")
 if k==3:
  pt=(1,2,8,11,6,0,7)
  assert [int(x(*pt))for x in H[4:6]]==[9,12]
  assert not any(f(*pt)for f in F.values())
 eq=list(F.values())+[H[4]-(9*z**4 if k==3 else 0),norm(k,0,T,H)]
 runs("cut_both_"+str(k),eq,36,mode,"zero monomial exponents z,e,g 0 1 1")
 eq=list(F.values())+[F[9].derivative(5),F[9].derivative(6)]
 runs("f9pair_"+str(k),eq,36,mode,"zero monomial exponents z,e,g 0 1 1"if k==1 else "unit at weight 32")

def infinity():
 T=nmod_mpoly_ctx.get(("u","v"),13)
 u,v=T.gens()
 o=u*0;one=u**0
 def pw(X,n,cap):
  ans=[one]
  for _ in range(n):ans=prod(ans,X,cap)
  return ans
 W=prod([one,o,-one],pw([one,u,v],2,4),6)
 H=prod(pw([one,o,-one],7,14),[one,u,v],16)
 assert H==root(W,16) and H[5]==8*u and H[15]==-u and H[16]==-v
 assert conv(H,H,26)==-one
 C=root(H,9)
 F=-2*C[9]
 assert not F%u
 V=pw(W,5,14)
 I=[o]+[x/(i+1)for i,x in enumerate(pw(C,3,6))]
 def column(L,j):
  V1=V[:]
  for i in (13,14):V1[i]-=W[1]**13*V[i-13]/2
  rhs=prod(V1,L,14)
  Y=prod(W,[x/(7-i)if i!=7 else o for i,x in enumerate(rhs)],14)
  val=conv(prod(I,V,7),L,7)
  val2=Y[0]
  S=[val2]
  for n in range(1,7):S.append(Y[n]-conv(C,S,n))
  assert S[6]==val
  return val,rhs[7],Y[14]-j
 x,y,t=column([o,6*one,W[1]],0)
 X,Y,U=column([o,o,o,3*H[15],H[16]],1)
 p=x*Y-y*X
 q=x*U-t*X
 r=(F//u).resultant(p,1)
 s=(F//u).resultant(q,1)
 assert (r.degrees()[0],s.degrees()[0])==(40,68) and r.gcd(s)==u**12
 print("Infinity: resultant degrees 40,68; gcd u^12",flush=True)
 return F,p,q
def specialize(k,items):
 T,F,P,H,G,R=data(k)
 z,a,b,c,d,e,g=T.gens()
 Q=items[0].context()
 u,v=Q.gens()
 tup=(u*0,2*u,u**2+2*v-1,2*u*(v-1),v*v-u*u-2*v,-2*u*v,-v*v)
 def ev(f):
  return f.compose(*tup)
 # Cross-context composition varies across python-flint versions.
 W7=comb(k+1,2)*tup[5]
 for f,h in zip([F[9],G,R],[items[0],W7*items[1],W7*items[2]]):
  assert ev(f)==h
 pt=[(1,7,5,2,1,6,2),(1,1,10,12,9,7,8),(1,2,8,11,6,0,7)][k-1]
 assert not any(x(*pt)for x in [*F.values(),G,R])
 print(k,"both raw cuts specialized correctly",flush=True)
if __name__=="__main__":
 parser=argparse.ArgumentParser()
 parser.add_argument("mode",nargs="?",default="check",choices=("check","run","identities"))
 mode=parser.parse_args().mode
 check=infinity()
 for k in (1,2,3):
  verify_normal(k)
  specialize(k,check)
  if mode!="identities":rank(k,mode)

