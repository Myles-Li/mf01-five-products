"""At infinity, D^2 with D(0) nonzero. No dependence on a 14th-order endpoint."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
 raise RuntimeError("enable assertions")
"""Square direction at Z=0. Solve coefficients x^13 to x^29 in scaled variables."""
from math import comb
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
def scaled():
    T=fmpq_mpoly_ctx.get(('m','n','u'))
    m,n,u=T.gens();o=m*0;one=o+1
    P=[o]*33
    for i,c in enumerate((one,m,n)):
        for j in range(14):
            P[2*j+i]+=(-1)**(13-j)*comb(13,j)*c
    for i in range(13):
        P[2*i+1]-=(2*one-u)*(-1)**(12-i)*comb(12,i)*13/(2*i+1)
    def part(f,w):return T.from_dict({t:c for t,c in f.to_dict().items()if t[0]+2*t[1]+t[2]==w})
    Y=[o]*17
    def sq(j):return sum((Y[i]*Y[j-i]for i in range(max(0,j-16),min(j,16)+1)),o)
    Y[13]=one
    for j in range(12,-1,-1):Y[j]=(part(P[13+j],0)-sq(13+j))/2
    assert not any(part(sq(j)-P[j],0)for j in range(13,30))
    A=fmpq_mat([[2*Y[j-i](0,0,0)if 0<=j-i<=16 else 0 for i in range(17)]for j in range(13,30)]).inv()
    for k in (1,2):
        g=[part(P[j]-sq(j),k)for j in range(13,30)]
        for i in range(17):Y[i]+=sum(A[i,j]*g[j]for j in range(17))
    assert not any(part(sq(j)-P[j],k) for j in range(13,30)for k in range(3))
    def val(v):
        assert v.q%13!=0
        return int(v.p)*pow(int(v.q),-1,13)%13
    return [[val((sq(j)-P[j]).to_dict().get(k,fmpq(0))/(169 if k==(0,0,0)else 13)) for k in ((0,0,0),(0,0,1),(1,0,0),(0,1,0),(2,0,0))]for j in range(12,2,-1)]

table=scaled()
assert table[:4]==[[5,2,0,10,8],[4,0,10,0,0],[8,5,0,6,10],[7,0,6,0,0]]
print("Inner coefficients", table[:4])
from frob_square import *
for a,b,c in inf_curves():
 T=a.context()
 t,=T.gens()
 I=t*0+1;O=I*0
 F,j,Et,pr,V=square_obst(a,b,c,'direct')
 _,_,_,_,_,_,_,last=square_obst(a,b,c,True)
 D2=product_poly([c,b,a,I],[c,b,a,I])
 X=D2+[O]*6
 V0=[x-c**22*y for x,y in zip(V,X)]
 W=[[O]*k+[I]+[O]*(12-k) for k in (12,11,10,9)]
 def projs(cols):
  Et.clear()
  Z=[pr(f)for f in cols]
  return [z[0]for z in Z],[z[1]for z in Z],Et[:]
 E=projs([X])[2][0]
 def checks(cols,overwrite=None):
  K,L,Es=projs(cols)
  if len(cols)==2:
   h=determinant(K)
   coeffs=[[K[1][i],-K[0][i]]for i in (0,1)]
  else:
   h=O
   coeffs=[[determinant([K[(i+1)%3],K[(i+2)%3]])for i in range(3)]]
  for coef in coeffs:
   ll=[sum(x*y for x,y in zip(v,coef))for v in zip(*L)]
   e=[sum(x*y for x,y in zip(v,coef))for v in zip(*Es)] if overwrite is None else overwrite
   q=last(ll)
   h=h.gcd(determinant([j,e,q]))
   for i in range(3):
    r,z=(i+1)%3,(i+2)%3
    def d(x,y):return x[r]*y[z]-x[z]*y[r]
    h=h.gcd(d(j,q)**2-4*d(j,e)*d(e,q))
  return h

 assert not F
 K,L,Es=projs([W[0],V0])
 h=determinant(K)
 for m in (0,1):
  ell=[x*K[1][m]-y*K[0][m]for x,y in zip(*L)]
  e=[x*K[1][m]-y*K[0][m]for x,y in zip(*Es)]
  q=last(ell)
  def d(x,y):return determinant([x,y,E])
  R=d(j,q)**2-4*d(j,e)*d(e,q)
  h=h.gcd(R)
 assert h==((t+7)**13 if a==I else t**13)
 assert checks(W[:2])==I
 z=checks([W[0],W[1],V])
 assert z==((t+7)**42 if a==I else t**60)
 g=checks(W[:3])
 assert g==((t+9) if a==I else t**18*(t*t+10*t+6))
 print("Two and three columns",a,h.factor(),z.factor(),g.factor())
from frob_square import *
from agent_gate.finite169 import gcd_all
T=nmod_mpoly_ctx.get(('u','v'),13)
u,v=T.gens()
I=u*0+1;O=u*0
for ct in (9,11):
 a,b,c=I,O,I*ct
 F,j,Et,pr,V=square_obst(a,b,c,'direct')
 _,_,_,_,_,_,_,last=square_obst(a,b,c,True)
 W=[[O]*k+[I]+[O]*(12-k) for k in (12,11,10,9)]
 for cols in (W,W[:3]+[V]):
  Et.clear()
  Z=[pr(f)for f in cols]
  K,L,Es=[z[0]for z in Z],[z[1]for z in Z],Et[:]
  p=determinant(K[:2]);assert p
  z=[x*u+y*v for x,y in zip(K[2],K[3])]
  co=[determinant([K[1],z]),determinant([z,K[0]]),u*p,v*p]
  assert all(not sum(x*r for x,r in zip(co,y))for y in zip(*K))
  ll=[sum(x*y for x,y in zip(z1,co))for z1 in zip(*L)]
  e=[sum(x*y for x,y in zip(z1,co))for z1 in zip(*Es)]
  q=last(ll)
  Fs=[determinant([j,e,q])]
  for i in range(3):
   r,s=(i+1)%3,(i+2)%3
   def d(x,y):return x[r]*y[s]-x[s]*y[r]
   Fs.append(d(j,q)**2-4*d(j,e)*d(e,q))
  h=gcd_all(Fs)
  assert h==(u-v if ct==11 and cols[-1]==V else I)
  print("Four columns",ct,p,h.factor())
  if h!=I:
   assert [int(f(1,1))for f in co]==[9,1,8,8]
   assert [int(f(1,1))for f in q]==[0,0,0]
