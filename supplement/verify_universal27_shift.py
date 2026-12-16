"""A common elimination of endpoint position for 180/176/170 and the 168 ordinary chart."""
from lastgate import forms,nmod_mpoly_ctx
from frob13 import write13
from verify_ordinary27_zero import root,conv,prod,wt,data_gen
from math import comb
from pathlib import Path
from flint import nmod_poly
import os,sys,subprocess
if not __debug__:raise RuntimeError("enable assertions")
def pw(Y,d,n):
 a=[Y[0]**0]
 for j in range(d):a=prod(a,Y,n)
 return a
def regular45():
 T=nmod_mpoly_ctx.get(tuple("zabcfh"),13)
 z,a,b,c,f,h=T.gens()
 D=[a**0,a,b,c]
 W=prod(D,D,6)+[h]
 W[6]+=f
 num=sum(w*z**(19-j)for j,w in enumerate(W))
 P=W+[0*z]*5+[-z**13*w for w in W]+[0*z]*12
 P[19]-=num
 assert root(P,5)==D+[0*z,0*z]
 return T,W,forms(P)[0]
def alternative45():
 T=nmod_mpoly_ctx.get(tuple("uzbcfh"),13)
 u,z,b,c,f,h=T.gens()
 D=root([u**0,u,b,c],3)
 W=prod(D,D,5)+[f,h]
 P=W+[0*z]*25
 for i in range(8):
  P[13+i]-=z**13*W[i]
  P[19]-=z**(19-i)*W[i]
 H=pw(P,7,16)
 for i in range(13,17):H[i]-=u**13*H[i-13]/2
 C=pw(P,10,9)
 G=[conv(H,H,i)-P[i]for i in range(26)]
 div=[conv(G[20:],pw(C,12,5),i) for i in range(6)]
 F=[-2*C[9],G[17],G[18],G[19],div[1]-C[1]*div[0]/2,div[5]]
 R,B,H0=regular45()
 w=R.gens()
 sub=(B[1],w[0],B[2],B[3],B[6],B[7])
 assert all(u.compose(*sub)==v for u,v in zip(F,H0.values(),strict=True))
 return list(reversed(F))
def graded(polys,weights,N,order,name,exe,prefix):
 source=Path("tmp")/(name+".txt")
 write13(source,polys,weights)
 args=["tmp/"+exe+".exe",str(source),str(len(weights)-1),str(N),"1","".join(map(str,weights[1:])),str(len(order)),prefix+order]
 result=subprocess.check_output(args,text=True)
 (Path("tmp")/(name+".log")).write_text(result,encoding="ascii")
 info=[line for line in result.splitlines() if line.startswith('pass') or 'dim_bound' in line and line.startswith(str(N)+' ')]
 print(name,info,result.splitlines()[-1],flush=True)
 return result.splitlines()
def run45(alt):
 name="verify_uv45"+("_alt"if alt else "")
 polys=alternative45()if alt else list(regular45()[2].values())
 order="515"if alt else "505"
 exe="ordinary_units_alt"if alt else "ordinary_units"
 result=graded(polys,(1,1,2,3,6,7),49,order,name,exe,"uv:")
 assert result[-1].endswith("codimension at most 5")
def square():
 x=nmod_poly([0,1],13)
 D=[x**0,x,9*x+10,9*x+9]
 def c(m,n):return (-1)**n*comb(m,n)%13 if 0<=n<=m else 0
 assert all(not sum(v*c(7,i-j)for j,v in enumerate(D))for i in (4,5))
 p=sum(v*c(10,9-j)for j,v in enumerate(pw(D,7,9)))
 R=x**5+2*x**4+6*x**3+12*x**2+x+5
 assert p==9*(x+1)**2*R
 assert R.gcd(R.derivative())==1 and R.gcd(D[3])==1
 print("square family, five distinct points",R,flush=True)
def first_gate(cross=False):
 for k in (1,2,3):
  T,F,L,J,E,q,P=data_gen(k)
  H=root(P,5)
  pol=list(F.values())+H[4:]
  if cross:pol.reverse()
  lines=graded(pol,wt,36,"0605600","uvH45_"+str(k)+("_alt" if cross else ""),"downcross13" if cross else "down13","eg:")
  assert lines[-1]in ("zero monomial exponents z,e,g 0 1 1","variable 6 unit at weight 6")
def identity():
 # Raw parameters. d is the adjusted 13-th coefficient, not the Q coefficient.
 T=nmod_mpoly_ctx.get(tuple('abcdefhilvw'),13)
 *w,v,gamma=T.gens()
 o=0*v
 W=[o+1]+list(w)
 P=W+[o]*3+[-v*t for t in W]+[o]*10
 assert len(W)==10 and len(P)==33
 P[19]-=gamma
 F,L,J,E,Q=forms(P)
 C=pw(W,10,9);B=C[:9]
 U=pw(W,7,25)
 D=(W[1]**13+v)/2
 V=[u if i<13 else u-D*U[i-13]for i,u in enumerate(U)]
 assert V[:17]==root(P,16)
 assert F[9]==-2*C[9]
 assert F[17]==-2*V[17]
 assert F[18]==-2*(V[18]+U[1]*V[17])
 assert F[19]==gamma-2*(V[19]+U[1]*V[18]+U[2]*V[17])
 inv=pw(B,12,8)
 assert not any(prod(inv,B,8)[1:])
 # Divide G after discarding rows 17,18,19 as in forms(P).
 # With these rows forced zero G_i = -2 sum U_{i-j} V_j for i=20..25.
 G=[conv(V[:17],V[:17],i)-P[i]for i in range(20,26)]
 assert all(g==-2*sum(U[i-j]*V[j]for j in range(17,i+1))for i,g in enumerate(G,20))
 div=prod(G,inv,5)
 assert div[:4]==L and F[25]==div[5] and F[21]==div[1]-C[1]*div[0]/2
 def row(T,i):
  return sum(C[i-j]*T[j]for j in range(19,i+1))-T[19]*inv[i-19]
 Y=V[:];Y[17]=Y[18]=o
 # Remove V17,V18 explicitly rather than reducing by a radical.
 raw=[-2*sum(U[i-j]*Y[j]for j in range(17,i+1))for i in range(20,26)]
 assert prod(raw,inv,5)==[-2*row(V,i)for i in range(20,26)]
 half=[o]*13+U[:13]
 def four(t):
  return [t[17],t[18],row(t,21)-C[1]*row(t,20)/2,row(t,25)]
 p,r=four(U),four(half)
 assert four(V)==[x-D*y for x,y in zip(p,r)]
 assert r[:2]==U[4:6]
 assert U[:6]==root(W,5)
 print("symbolic in 9 W coefficients, v and gamma", [len(f) for f in p], [len(f) for f in r],flush=True)
 return p,r
def check_top(k,cross=False,cap=42):
 assert k in (1,2)
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 if k==1:
  # W2+4 W1^2=b-2az+z^2+4(a-2z)^2
  solved=2*a*z-z*z-4*(a-2*z)**2
  assert not (P[2]+4*P[1]**2).compose(z,a,solved,c,d,e,g)
  G=[b-z*z]+[u.compose(z,a,solved,c,d,e,g)for u in F.values()]
 else:
  assert not P[1].compose(z,3*z,b,c,d,e,g)
  G=[a-z]+[u.compose(z,3*z,b,c,d,e,g)for u in F.values()]
 if cross:G.reverse()
 return graded(G,wt,cap,"0605600","uvtop_"+str(k)+("_alt"if cross else ""),"downcross13" if cross else "down13","eg:")
def check_four(k,cross=False,cap=44):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 H4=root(P,4)[4]
 assert H4.derivative(4)==7
 base=d-2*H4
 assert not H4.compose(z,a,b,c,base,e,g)
 G=[d-z**4]+[u.compose(z,a,b,c,base,e,g)for u in F.values()]
 if cross:G.reverse()
 return graded(G,wt,cap,"0605600","uvfour_"+str(k)+("_alt"if cross else ""),"downcross13" if cross else "down13","eg:")
def degree_test():
 for n in (7,8,9):
  R=nmod_mpoly_ctx.get(tuple("abcdefghi"[:n]),13)
  W=[R.constant(1),*R.gens()]
  U=pw(W,7,18)
  F=pw(W,10,9)[9]
  d=F.derivative(n-1)
  expected={7:-W[2]-4*W[1]**2,8:-W[1],9:R.constant(10)}
  assert d==expected[n]
  assert not F.derivative(5).derivative(5) and not d.derivative(5)
  V=U[4]*U[18]-U[5]*U[17]
  bydegree={}
  for power,c in V.to_dict().items():
   key=sum(power[5:])
   bydegree.setdefault(key,{})[power]=int(c)
  assert max(bydegree)==3 and R.from_dict(bydegree[3])==9*U[4]*W[6]**3
  print("n",n,"coeff",d,"cubic verified",flush=True)

if __name__=='__main__':
 if os.name=='nt':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 square()
 identity()
 degree_test()
 alternative45()
 for mode in sys.argv[1:]:
  assert mode in ('main','cross')
  cross=mode=='cross'
  run45(cross)
  first_gate(cross)
  for k in (1,2):
   line=check_top(k,cross)[-1]
   assert line in ('unit at weight 41','zero monomial exponents z,e,g 0 0 1')
  for k in (1,2,3):
   line=check_four(k,cross)[-1]
   assert line in ('zero monomial exponents z,e,g 0 1 1','variable 6 unit at weight 6')



