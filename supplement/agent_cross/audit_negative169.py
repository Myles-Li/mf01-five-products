"""Non-even direction with nu(g)<0, also compare ordinary nu(g)>=0 non-collision.
No imports from project. Monic division in x over F13[b,t], Sylvester gcd checks.
"""
from math import comb
from flint import ctx,nmod_mpoly_ctx,nmod_poly,nmod_mat
import os,ctypes
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError('assertions required')
def det(M):
 if len(M)==1:return M[0][0]
 return sum((-1)**i*v*det([r[:i]+r[i+1:]for r in M[1:]])for i,v in enumerate(M[0])if v)
def cof(M):return [(-1)**i*det([r[:i]+r[i+1:]for r in M])for i in range(len(M)+1)]
def quad():
 T=nmod_mpoly_ctx.get(('x','b','t'),13)
 x,b,t=T.gens();o=x*0;I=x**0
 N=(x*x+t)*(x*x+x+b)**2
 S=(x*x+t)**7*(x*x+x+b)
 assert S*S-x**26*N==t**13*N
 def h(P,n):
  return T.from_dict({(0,i,j):v for (k,i,j),v in P.to_dict().items()if k==n})
 B=x**8
 for i in range(7,-1,-1):B+=h(S-B*B,8+i)*x**i/2
 c=h(B,7)/2
 def pi(f):
  r=f%B
  return [h(r,6),h(r,5),h(r,3)-c*h(r,4)]
 E=pi(N);J=pi(B*B-S);F=h(B*B-S,7)
 assert E[0]==1
 e=[J[i]-E[i]*J[0]for i in (1,2)]
 assert F.resultant(e[0],2).gcd(F.resultant(e[1],2))==(b+3)**4
 assert F.subs({'b':-3}).gcd(e[0].subs({'b':-3})).gcd(e[1].subs({'b':-3}))==t**4
 disc=(t-b)**2+t
 assert F.resultant(disc,2)==3*b*b*(b*b+2*b+7)
 assert F(0,0,-1)==2
 def col(f):
  g=f%S
  q=[h(g,k)for k in (15,14,13)]
  for i,v in enumerate(q):g-=x**(15-i)*v
  L,V=divmod(g,B)
  q.extend([h(L,3)-c*h(L,4),h(V,7)])
  return q,L-h(L,0)
 W=sum(comb(13,i)//13*x**(2*i)*t**(13-i)for i in range(1,13))
 def parts(L):
  y=list(map(col,L));return [list(r)for r in zip(*(v[0]for v in y))],[v[1] for v in y]
 def checkq(k,l):
  Q=pi(sum(u*v for u,v in zip(k,l))**2)
  return [Q[i]-E[i]*Q[0]for i in (1,2)]
 def sat(f):
  assert f
  while not (d:=f.gcd(t*disc)).is_constant():f=f//d
  return f
 def res(f):return F.resultant(sat(f),1)
 U=[x**26,x**27,x**13,x**13*N]
 A,L=parts(U+[x**25])
 assert res(det(A)).gcd(res(checkq(cof(A[:4]),L)[0]))==t
 B1,L1=parts(U+[-W*N,x**25])
 y,z=checkq(cof(B1),L1)
 assert res(y).gcd(res(z))==t**6
 print('both ordinary quadratic-product obstructions, gcd t and t^6')
 p=b*b+2*b+7;s=2*b+11
 def at(f):return f.compose(x,b,3*b+11)%p
 K=(x-s)**8*(x+s)**7*(x+1+s)
 assert at(S)==K%p
 G=[K*K//(x-s)**i for i in (9,10)]
 yy=[x**26,x**13,x**13*N]
 A,L=parts(yy+[x**25]+G)
 C=cof([list(map(at,r))for r in A])
 assert at(C[1])==11 and at(checkq(C,L)[0])==2*b+3
 print('nu(g)<0 collision: second minor 11, obstruction 2b+3')
 A,L=parts(yy+[-W*N,x**25]+G)
 A=[list(map(at,r))for r in A]
 assert at(det([r[:5]for r in A]))==11*b+12
 U=cof([r[:6]for r in A])+[o]
 V=cof([r[:5]+r[6:]for r in A]);V.insert(5,o)
 a,z=map(at,checkq(U,L))
 d,f=map(at,checkq(V,L))
 t1,t2=map(at,checkq([u+v for u,v in zip(U,V)],L))
 ab=t1-a-d; cd=t2-z-f
 assert at((a*f-z*d)**2-(a*cd-z*ab)*(ab*f-cd*d))==9*b+3
 print('nu(g)>=0 collision: homogeneous resultant 9b+3')
def inner():
 x=nmod_poly([0,1],13)
 C=x*x+1; S=C**7
 y=(4*x**13*C-x**25)//S
 G=(4*x**13*C-x**25)-S*y-x**13
 assert G[9]==8 and not G[11] and not G[13]
 W=C*sum((comb(13,i)//13)*x**(2*i)for i in range(1,13))
 # Explicit linear correction of S and of the projection remainder at x^7.
 deriv=[(4*x**14-y*7*x*C**6)%S,(8*x**14*C-y*x*S)%S,W%S]
 assert [[int(p[j])for p in deriv]for j in (12,10,8)]==[[6,12,5],[3,0,7],[6,9,3]]
 T=x**7
 for j in range(6,-1,-1):T+=(S-T*T)[7+j]*x**j/2
 assert (T*T-S)[6]==9
 U,E=divmod(G,T)
 assert U==8*x*x+5
 shift=7*x*C**6//(2*T)
 Q,R=divmod(10*deriv[0]+deriv[2]-10*shift*U,T)
 assert Q[3]==3*U[2] and R[6]==3
 assert (24*9+6)%13==1
 # Normalize the two forced signs u=1, t=2 and build the four columns.
 N=(x*x+2)*(x+2)**2
 L=(x*x+2)**7*(x+2)
 H=nmod_mat([[int((v%L)[j])for v in (x**26,x**13,x**13*N,x**25)]for j in (14,13,12,11)],13)
 assert H.det()==11
 print('moving divisor check: E6/(hv)=3 versus 1, and quartic det 11')
if __name__=='__main__':quad();inner()


