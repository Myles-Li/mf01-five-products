"""Verify the 36 lifted rows and six targets independently of matrix176.py."""
from verify import *
r,F18,Fs,goals=forms(None)
rho=r.subs({'t':0})
assert not (r-rho)%t
u=g+(r-rho)//t
B=[t**j for j in range(7)]+[u,u*u]
P9=clear_g(F18,r,3)
assert P9.degrees()[0]==9 and P9.coeffs()[0]==4
R=nmod_mpoly_ctx.get(('g','z','L','b','d'),13)
gg,zz,LL,bb,dd=R.gens()
def at0(p):return p.compose(gg*0,zz,LL,bb,dd,gg)
R0=at0(F18)
assert R0.degrees()[0]==3 and R0.coeffs()[0]==8 and at0(rho)
wt=(0,3,6,9,12,15,18,6,12)
def checkrow(f,w,x):
 h,n=map(int,f.readline().split());assert h==w
 v=[{}for _ in wt]
 for _ in range(n):
  i,a,j,k,Q,y=map(int,f.readline().split())
  assert 0<=i<9 and 0<y<13 and min(a,j,k,Q)>=0
  assert wt[i]+a+4*j+5*k+2*Q<=w
  key=0,a,k,Q,j,0
  assert key not in v[i]
  v[i][key]=y
 y=sum((U.from_dict(v[i]).compose(t,z,L,b,d,g)*B[i] for i in range(9)),Z)
 rem=x-y
 assert not clear_g(rem,r,6)%P9
 assert not (at0(rem)%R0)%at0(rho)
a=1+z
c=t-(8*z**3+12*z*z*a+11*z*a*a+6*z*b+10*a**3+3*a*b)/2
with (base/'six.txt').open()as f:
 for i,x in enumerate([g,g*z,g*c,g*d,goals[2],g*g]):
  checkrow(f,(6,7,9,10,11,12)[i],x)
 assert not f.read().strip()
 print('All six targets agree on t=0 and t nonzero.',flush=True)
with (base/'relative.txt').open()as f:
 assert tuple(map(int,f.readline().split()))==(9,36,*wt)
 for i,x in enumerate(Fs):
  for j in range(9):checkrow(f,(17,19,21,25)[i]+wt[j],x*B[j])
  print('Block',i,'checked on both charts.',flush=True)
 assert not f.read().strip()
