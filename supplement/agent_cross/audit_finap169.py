"""Direct P->S->B->G,J->U,E,Q checks, independent of other project programs.
All assertions are exact.  u^2=0 for linearized rows, u^15=0 for AP unequal.
"""
from flint import ctx, nmod_mat, nmod_mpoly_ctx, nmod_poly, fmpq_mpoly_ctx
from math import comb
from fractions import Fraction

import os,ctypes
if os.name == 'nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
R=nmod_mpoly_ctx.get(("u","l"),13)
u,l=R.gens()
Phi=sum(l**j for j in range(5))
O=0*u; I=1+O
X=nmod_poly([0,1],13);Y=X**2-1
nmax=2
def red(a):return a%u**nmax%Phi
def coeff(a,j):return R.from_dict({(0,b):c for (i,b),c in a.to_dict().items() if i==j})
def scalar(a):
 assert a.is_constant()
 return int(a[(0,0)])
def pick(a,j=1):return scalar(coeff(a,j))
def conv(a,b,i):
 return red(sum((a[k]*b[i-k]for k in range(max(0,1+i-len(b)),min(i+1,len(a)))if a[k] and b[i-k]),O))
def product(a,b):return [conv(a,b,i) for i in range(len(a)+len(b)-1)]
def root(a):
 c=[I]; assert a[0]==I
 for j in range(1,(len(a)+1)//2):c.append(red(7*(a[j]-conv(c,c,j))))
 return c
def gate(p):
 # p,s,b,j,g stored in descending powers. Quotient and remainder in ascending powers.
 s=root(p);b=root(s)
 j=[a-z for a,z in zip(product(b,b),s)]
 g=[a-z for a,z in zip(product(s,s),p)]
 assert not any(j[:9]+g[:17])
 v=g[:]
 for k in range(17,25):
  for i in range(1,9):v[k+i]=red(v[k+i]-v[k]*b[i])
 eu=v[25:][::-1]; L=v[17:25][::-1]
 q=product(L,L)
 for i,m in enumerate(b):q[8-i]=red(q[8-i]-L[4]**2*m)
 return j[::-1],g[::-1],L,eu,q
def lift(a,n=32):return [int(a[j])*I for j in range(n,-1,-1)]
def perturb(a,f):return [z+u*y for z,y in zip(lift(a),lift(f))]
def scan(rows):
 j,g,L,e,q=rows
 return [g[15],g[14],g[13],L[3],e[7],L[4],L[2],L[1],e[6],e[5],e[3]]
def P(i):return Y**16//(X-(1 if i>0 else -1))**abs(i)
def response(f):return [pick(a)for a in scan(gate(perturb(Y**16,-f)))]
def col(q):return nmod_mat(len(q),1,q,13)
def solve(A,V):
 return [int(z)for z in (A.inv()*col(V)).entries()]
def rows():
 global nmax
 nmax=2
 mat=nmod_mat([response(f)[:5] for f in [P(9),P(-9),P(10),P(-10),X**13]],13).transpose()
 assert mat.tolist()==[[9,9,10,3,0],[9,4,6,6,0],[2,2,0,0,1],[1,1,7,6,4],[0,0,0,0,7]]
 assert mat.rank()==4 and not any((mat*col([8,5,1,1,0])).entries())
 G=gate(perturb(Y**16,-(8*P(9)+5*P(-9)+P(10)+P(-10))))[1]
 scalar0=pick(G[12]);assert scalar0
 assert nmod_poly([pick(z)for z in G],13)==scalar0*Y**6
 assert (-2*8*scalar0)%13==9
 print('five rows rank 4, exact kernel, G0=9Y^6')
 f=[P(9),P(-9),P(-10),X**13*Y**3,X**13]
 m=nmod_mat([response(v)[:5] for v in f],13).transpose()
 out=[]
 for i in (11,-11):
  co=solve(-m,response(P(i))[:5])
  row=response(P(i)+sum(x*y for x,y in zip(co,f)))
  assert not any(row[:5]);out.append(co+row[5:])
 assert out==[[8,1,12,1,11,3,4,2,0,9,9],[6,3,12,1,11,0,3,2,0,9,9]]
 for s in [1,-1]:
  a=P(13*s)*s # signed local denominator
  a-=X**13*(response(a)[4]*2%13)
  assert response(a)[4]==0 and response(a)[8:]==[1,(s*9)%13,(s*9)%13]
 J=[]
 for i in (5,6,7):
  # First-order change in P^{1/4}/Y^4 by (X-1)^(-i)
  j=gate(perturb(Y**16,4*P(i)))[0]
  J.append([pick(j[k])for k in [7,6,5,3]])
 assert J==[[7,7,5,8],[1,8,11,1],[4,5,10,9]]
 print('weight-11 elimination',out,'weight-13 projection, J rows passed')
def center():
 global nmax
 nmax=2
 p=Y**16+Y**14
 def raw(f,j,k):
  return sum(pick(f[2*m+k])*comb(m,j) for m in range(j,(len(f)+1-k)//2))%13
 table=[]
 for i in range(15):
  for k in (0,1):
   j,g,L,e,q=gate(perturb(p,X**k*Y**i))
   assert not any(raw(f,d,1-k) for f,d in [(g,7),(j,3),(L,1),(e,3),(q,3)])
   vals=[raw(f,d,k) for f,d in [(g,7),(j,3),(L,1),(e,3),(q,3)]]
   if k:assert vals==old
   old=vals
   if i==14:assert raw(g,6,k)==11
  if i%2==0 or i<3:assert not any(vals)
  else:table.append(vals)
 m=nmod_mat(table[::-1],13).transpose()
 assert m.tolist()==[[6,11,7,12,0,0],[2,6,0,0,0,0],[6,12,3,10,12,0],[6,7,2,10,10,12],[8,0,3,2,6,0]]
 # Derive interpolation coefficients by literal long division at a=1 in integers.
 h=[0]*14+[1]
 for k in [14,13]:
  for j in range(14):h[j+k-13]-=h[k]*comb(13,j)*(-1)**(13-j)
 assert all(-h[i]==(-1)**(13-i)*comb(14,i)*(13-i)for i in range(13))
 assert [-h[j]//13%13 for j in [12,11,10,9]]==[6,4,3,5]
 t0=nmod_mat([[6,11,0],[2,6,0],[6,7,-7]],13);assert t0.det()
 assert solve(nmod_mat([[6,11],[2,6]],13),[-7,0])==[10,1]
 assert (6*10+12+3)%13==10 and 12%13==(-1)%13
 assert (6*2-2)%13==10
 assert (6*9+11)%13==0 and (2*9+6)%13==11 and 8*9%13==7
 print('center interpolation, six linearized rows, pivot and terminal units passed')



def finite(beta1,beta2):
 global nmax
 nmax=15
 def build(s,ts,a,b):
  # r = sX-1, W = 1+z^2+ts*((9-3 alpha)z^3+4 alpha z^5-beta z^13)
  r=s*X-1
  w=[(0,I),(2,ts**2),(3,(9-3*a)*ts**4),(5,4*a*ts**6),(13,-b*ts**14)]
  return [red(sum((int((r**(16-i))[j])*m for i,m in w),O)) for j in range(16,-1,-1)]
 a1=9+5*l;a2=9+5*l**4
 assert not (4*(a1-l*a2)+10*(1-l))%Phi
 assert not (-2*(a1-l**2*a2)+5*(1-l**2))%Phi
 p=product(build(1,u,a1,beta1),build(-1,u*l,a2,beta2))
 rows0=gate(p)
 j,g,L,e,q=rows0
 for i in range(16):assert g[i]%u**12==9*int((Y**6)[i])*u**10
 # Restore the three top rows by perturbing the actual input, not its tail.
 basis=[P(9),P(-9),P(-10)]
 m=nmod_mat([response(h)[:3] for h in basis],13).transpose().inv()
 def correct(v):
  return [red(sum((int(m[i,k])*v[k]for k in range(3)),O))for i in range(3)]
 d=correct([coeff(v,12)for v in scan(rows0)[:3]])
 def add(a,v,r):
  return [red(x+y*r)for x,y in zip(a,lift(v))]
 for z,h in zip(d,basis):p=add(p,h,u**12*z)
 rows1=gate(p)
 assert not any(v%u**14 for v in scan(rows1)[:5])
 # Eliminate E7 at weight 14 by a new X^13 term, free endpoint coefficient.
 p=add(p,X**13,2*u**14*coeff(scan(rows1)[4],14))
 j,g,L,e,q=gate(p)
 assert not e[7] and not j[7]%(u**7)

 assert not any(z%u**14 for z in e)
 assert (L[4]//u**10)%u==9
 assert not any(z%u**10 for z in L)
 B=root(root(p))[::-1]
 L=[z//u**10 for z in L];q=product(L,L)
 for i,h in enumerate(B):q[i]=red(q[i]-L[4]**2*h)
 def proj(z,k):
  assert not any(z[i]%(u**k) for i in (6,5,3))
  return [coeff(z[i],k)for i in (6,5,3)]
 jj,ee,qq=proj(j,6),proj(e,14),proj(q,2)
 assert jj==[2*l+2,10*l+3,6*l+7]
 assert qq==[6*l**2+11*l+6,l**2+12,11*l**2+2]
 ee0=[12*l**3+l**2+12*l,11*l**3+6*l**2+l+12,9*l**3+4*l**2+12*l+8]
 ee1=[beta1+l**4*beta2,9*(beta1-l**4*beta2),9*(beta1-l**4*beta2)]
 assert ee==[red(a+b) for a,b in zip(ee0,ee1)]
 print('beta',beta1,beta2,'J',jj,'Q',qq,'E',ee)
 return jj,ee,qq
def terminal():
 j,e,q=finite(0,0);finite(1,0);finite(0,1)
 det=lambda v,w:v[0]*w[1]-v[1]*w[0]
 d=red(-e[2]-2*e[1])
 assert d==8*l**3+10*l**2+12*l+7
 E=[e[0]+2*u-d,e[1]+9*d,e[2]+9*d]
 assert not red(E[2]+2*E[1])
 p=(u**3*(9+5*l**4)**13-l**3*(u-d)**3*(9+5*l)**13)%Phi
 r=(det(j,q)**2-4*det(j,E)*det(E,q))%Phi
 # Independent Euclidean algorithm over F_13[l]/Phi; Phi irreducible as ord_5(13)=4.
 assert pow(13,2,5)==4 and pow(13,4,5)==1
 def inv(c):
  v=I; m=13**4-2
  while m:
   if m&1:v=(v*c)%Phi
   m>>=1;c=c*c%Phi
  return v
 def gcd(a,b):
  while b:
   d=b.degrees()[0];c=inv(coeff(b,d));assert c*coeff(b,d)%Phi==1
   while a and a.degrees()[0]>=d:
    i=a.degrees()[0]
    a=(a-u**(i-d)*b*coeff(a,i)*c)%Phi
   a,b=b,a
  return a
 assert gcd(p,r).degrees()[0]==0
 assert r.resultant(p,0)%Phi==l**3+8*l**2+l
 f=lambda x:-6*x**9-2*x**7+4*x**3
 y=lambda x:-3*x**11+2*x**9-6*x**7+x**5-2*x**3
 a=(f(l*u)-f(u))%Phi//u**3;b=(y(l*u)-l*y(u))%Phi//u**3
 assert gcd(a,b).degrees()[0]==0
 assert a.resultant(b,0)%Phi==8*l**3+4*l**2+4*l+8
 print('unequal: both Euclidean tests over F_13^4 passed')


def choose(s,n):
 c=Fraction(1)
 for j in range(n):c=c*(s-j)/(j+1)
 return c
def cv(c):return int(c.numerator)*pow(int(c.denominator),-1,13)%13
def heads():
 k=fmpq_mpoly_ctx.get(('A','B','C','z'));A,B,C,z=k.gens()
 W=(1+A*z)**3+B*z*z*(1+A*z)+C*z**3
 m=nmod_mpoly_ctx.get(('A','B','C'),13);a,b,c=m.gens()
 def powers(s):
  H=L=z**0
  for i in range(1,11):
   L=L*(W-1)%z**11; coef=choose(s,i)
   H+=L*coef.numerator/coef.denominator
  return [m.from_dict({idx[:3]:int(q.p)*pow(int(q.q),-1,13)%13 for idx,q in H.to_dict().items() if idx[3]==d})for d in range(11)]
 h=powers(Fraction(1,2));d=powers(Fraction(1,4))
 assert h[9]==10*c*(b**3+10*c*c) and h[10]==3*(a*c+7*b**2)*(b**3+10*c*c)
 assert d[5]==-b*c
 assert d[6]==a*b*c+3*b**3+6*c**2
 assert 10*9%13==8*8%13 and 10*4%13==5*8%13
 # U_6 residue multiplier relative to U_5 is 2*s at the endpoint s.
 assert (comb(4,1)*2**3-2*2**4)%13==0
 print('centered-cubic heads, common scale and residue multiplier passed')
def derivs():
 # Compute [eta] and [eta t] by the binomial theorem; eta=13, eta^2=t^2=0.
 # Here u stands for z and l for the center.
 k=fmpq_mpoly_ctx.get(('z','a'),);z,a=k.gens()
 w=(1-a*z)**13*(1+13*a*z+(1+91*a*a)*z**2+(13*a+455*a**3)*z**3)
 assert w.derivative(1)==-13*z**4*(1-a*z)**12*(560*a**3+14*a)
 b=(1-a*z)**13*z**3
 assert b.derivative(1)==-13*z**4*(1-a*z)**12
 def divided(f):
  data={}
  for m,q in f.to_dict().items():
   if m[0]>12:continue
   assert int(q.q)==1 and not int(q.p)%13
   data[m]=int(q.p)//13%13
  return R.from_dict(data)
 def v(q):
  return sum((cv(choose(q,n))*u**(2*n) for n in range(7)),O)
 s,d=Fraction(1,2),Fraction(1,4)
 jac=lambda r:cv(r)*v(r-1)
 jac2=lambda r:cv(r*(r-1))*v(r-2)
 j,jq=jac(s),jac(d)
 W=divided(w-1-z*z)
 assert coeff(j*((9-3*l)*u**3+4*l*u**5),9)==12
 assert coeff(j*u**2,10)==1 and coeff(j*u**3,9)==10
 assert coeff(jq*u**3,5)==12 and coeff(j*u**3,11)==1
 assert coeff(jq*u**2,6)==9 and coeff(jq*u**2,5)==0
 assert coeff(v(s),10)==8 and coeff(v(s),12)==7 and coeff(v(d),6)==3
 assert 10*pow(2,9,13)%13*pow(pow(2,10,13),-1,13)%13==5
 U=W-coeff(j*W,10)*u**2-4*coeff(j*W,9)*u**3
 assert not coeff(j*U,9) and not coeff(j*U,10)
 p=coeff(jq*U,5);h=coeff(j*U,11);g=coeff(jq*U,6);r=coeff(jq*U,7)
 V=9*divided(b-z**3)
 C=9*u**3*U
 V-=4*coeff(j*V+jac2(s)*C,9)*u**3
 H=j*V+jac2(s)*C;D=jq*V+jac2(d)*C
 assert not coeff(H,9)
 v1=coeff(D,6);p1=coeff(D,5);n1=coeff(H,10)
 x=l
 assert p==-6*x**9-2*x**7+4*x**3 and h==-3*x**11+2*x**9-6*x**7+x**5-2*x**3
 assert g==5*x**10+8*x**8+3*x**4 and r==2*x**9+11*x**7+x**5+8*x**3
 assert p1==10*x**10+3*x**8+4*x**6+10*x**4+4*x**2
 assert v1==11*x**9+8*x**7+5*x**5+10*x**3+9*x
 assert n1==8*x**9+9*x**7+2*x**5+x
 Z=v1+9*(h-n1)-x*(p1+3*g)-9*r
 assert Z==3*x**9+4*x**7+7*x**5+7*x**3
 assert g.derivative(1)==x*p.derivative(1)
 print('all seven response polynomials, Z and v derivative checked by dual binomial expansion')
 y=u
 def cp(f):return R.from_dict({(b,a):c for (a,b),c in f.to_dict().items()})
 def dif(f):
  q=(f-cp(f))//(x-y);assert q*(x-y)==f-cp(f);return q
 dp,dh,dv=map(dif,(p,h,g))
 assert dp.resultant(dh,0).gcd(dp.resultant(dv,0))==x**6*(x*x+1)**2
 for t in [0,5,8]:
  i,j0,k0=[m.subs({'l':t})for m in (dp,dh,dv)]
  assert not ((y-t)**3)%i.gcd(j0).gcd(k0)
 H=p//x**3
 assert h.gcd(cp(h).resultant(dp,0))==x**3
 assert H.gcd(h*g*H.derivative(1)*cp(H).resultant(dif(Z),0))==1
 P=x**4+6*x*x+7
 assert p.derivative(1)==11*x*x*(x*x+1)*P
 assert P.gcd(P.derivative(1)*p*h.derivative(1)*r.derivative(1))==1
 print('all off-diagonal and midpoint exclusions passed')
 for t in [5,8]:
  moments=[u**2,u**3,-u**4*(1-t*u)**12,12*u**5*(1-t*u)**11]
  mat=nmod_mat([[pick(h0*z0,i)for h0,i in [(jq,5),(j,9),(j,10),(j,11),(jq,6)]] for z0 in moments],13).transpose()
  z=solve(nmod_mat([q0[:3]for q0 in mat.tolist()[:3]],13),[-v0[3]for v0 in mat.tolist()[:3]])
  z+=[int(h0) for h0 in (mat*col(z+[1])).entries()][3:]
  assert z==([7,12,11,11,6]if t==5 else [6,12,2,11,7])
  assert (560*t**3+14*t)%13==0 and (1680*t**2+14)%13!=0
  print('same center',t,'moment column',z)
if __name__=='__main__':
 heads();rows();derivs();center();terminal()


