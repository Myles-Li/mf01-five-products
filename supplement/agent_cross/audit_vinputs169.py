"""Cross-check four archived .polys/.seed inputs and v5 square identities."""
from audit_27coeff import *
def verify(folder):
 for mode in ('a0','t0','t2','t10'):
  fixed=mode.startswith('t')
  T=nmod_mpoly_ctx.get(tuple('acdefv'if fixed else 'bcdefv'),13)
  a,c,d,e,f,v=T.gens()
  O=0*a;I=O+1
  if fixed:b=int(mode[1:])*a*a
  else:b,a=a,O
  F,_=equations([O]*25+[v,f,e,d,c,b,a,I])
  k=8 if fixed else 5
  compare(folder+'v169_'+mode+str(k), (1 if fixed else 2,3,4,5,6,7), F[:3]+F[4:],v**k)
def v5():
 # S^rev = (N^rev)^7(1-7 N_1^13 u^13) through descending power 15.
 T=nmod_mpoly_ctx.get(('a','p','b','c','v'),13)
 a,p,b,c,v=T.gens();O=a*0;I=O+1
 row=[I,4*a,6*a*a+p,4*a**3+b+2*p*a,a**4+p*a*a+a*b+c,v]
 S=[I]
 for _ in range(7):S=mul(S,row)[:16]
 for j in range(13,16):S[j]-=7*(4*a)**13*S[j-13]
 F=mul(S,S)
 assert F[:16]==row+[O]*10
 W,R=divmod(F[19]-10*b*F[16]+a*F[18],v)
 assert not R and W
 U=[W]+[F[j]for j in (16,18,20,21)]
 import subprocess,sys
 r=subprocess.check_output([sys.executable,'-B','agent_gate/v5.py'],text=True).splitlines()
 i=0
 for y,f in zip((14,16,18,20,21),U):
  k,m=map(int,r[i].split());i+=1
  assert k==y and len(f)==m
  terms={}
  for j in range(m):
   k,*n=map(int,r[i+j].split())
   assert tuple(n)not in terms and 1<=k<=12
   terms[tuple(n)]=k
  i+=m
  assert T.from_dict(terms)==f
 assert i==len(r)
 print('v5 Frobenius comparison ok')
if __name__=='__main__':verify('../agent_gate/');v5()

