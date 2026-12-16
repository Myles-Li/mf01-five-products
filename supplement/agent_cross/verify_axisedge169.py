"""Verify tau=1/24 in the origin chart."""
from zerocenter169 import *
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
def edge():
 b,c,d,e,f,h=nmod_mpoly_ctx.get(('b','c','d','e','f','h'),13).gens()
 p=[1+0*b,b*0,b,c,d,e,f];P=p+[0*b]*6+[h*x for x in p]+[0*b]*12
 F,L,J,E,Q=forms(P)
 at0=lambda g:g.compose(b,b*0,b*b/4,b*0,f,h)
 assert at0(F[17].derivative(3)) or at0(F[17].derivative(2))
 assert F[17].subs({'c':0,'e':0})==5*h*(b*b+9*d)
 assert at0(F[18])==f*(b**3+9*f)*(b**3+11*f)
 assert at0(F[25])==8*h*f*f
 assert at0(J[2])==6*h
 for ff in (10,7):
  at=lambda p:p.subs({'b':1,'c':0,'d':10,'e':0,'f':ff})
  D=det([[at(F[k].derivative(j))for j in [1,2,3,4]]for k in [9,17,18,21]])
  assert D==(11 if ff==10 else 8)*h
  print('Jacobian',ff,D)
def test(C,B,sm):
 (b,r,d,s,f,u),D,v=centered(C)
 K=[9,17,18,21]+(['q2','q3']if sm else [11,13])
 if sm and C=='c':
  sub=lambda g:g.subs({'b':B})
 elif C=='c':
  v0=u-D[13]/6
  sub=lambda g:g.compose(b,r,d,s,f,v0).subs({'b':B})
 else:sub=lambda g:g.subs({'b':B})
 G=gb([sub(D[k])for k in K])
 R=reducer(G)
 if C=='c' and sm:
  p=R(sub(D[20]))
  assert not R(p*p)
 if sm:
  G=gb([sub(D[k])for k in [9,17,18,21,'q2',20]])
  R=reducer(G)
 p=R(sub(D[25]))
 for i in range(4):p=R(p*p)
 if p:
  p=R(sub(D[25])*sub(v)*sub(u))
  for i in range(4):p=R(p*p)
 assert not p
 print(C,B,'small'if sm else 'big','F25 radical test passed')
if __name__=='__main__':
 edge()
 for B in (0,1):
  for C in ('e','c'):
   for sm in (False,True):test(C,B,sm)

