"""Hensel proof for v(Z)=1 in the balanced 169 infinity square chart."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.direct169 import direct
if not __debug__:
 raise RuntimeError("enable assertions")
from flint import nmod_poly,fmpz_mod_poly_ctx
def det(M):
 if len(M)==1:return M[0][0]
 return sum((-1)**i*f*det([r[:i]+r[i+1:]for r in M[1:]]) for i,f in enumerate(M[0]))
def conv(A,B,n):
 return sum(A[k]*B[n-k] for k in range(max(0,n+1-len(B)),min(n+1,len(A))))
def full(H,W,p):
 o=H[0]*0;I=o+1
 b=[I]
 for i in range(1,9):
  b.append((H[i]-conv(b,b,i))*pow(2,-1,p))
 c=b[1]*pow(2,-1,p)
 J=[conv(b,b,i)-H[i]for i in range(9,14)]
 j=[J[1],J[2],J[4]-c*J[3]]
 def proj(G):
  L=[]
  for i in range(4):L.append(G[12-i]-sum(L[k]*b[i-k] for k in range(i)))
  E=[G[i]-sum(L[k]*b[12-i-k] for k in range(4)if 0<=12-i-k<=8)for i in range(9)]
  e=[E[i]-E[8]*b[8-i]for i in range(8)]
  return [L[1]-c*L[0],e[7]],[e[6],e[5],e[3]-c*e[4]],L
 K,_,_=proj(W)
 P,_,_=proj([o]*12+[I]);Q,_,_=proj([o]*11+[I,o])
 d=det([P,Q])
 G=[d*x for x in W]
 G[12]+=det([Q,K])
 G[11]+=det([K,P])
 k,e,L=proj(G)
 assert not any(k)
 a=[conv(L,L,i)-L[0]*L[0]*b[i]for i in range(6)]
 q=[a[2],a[3],a[5]-c*a[4]]
 F=[J[0],det([j,e,q])]
 for i in range(3):
  r,s=(i+1)%3,(i+2)%3
  def w(x,y):return x[r]*y[s]-x[s]*y[r]
  F.append(w(j,q)**2-4*w(j,e)*w(e,q))
 return F,G,d

from math import comb
def run(mode,N=28):
 mod=13**(N+3)
 R=fmpz_mod_poly_ctx(mod)
 t=R.gen();I=t*0+1;o=t*0
 P=t*t+10*t+6 if mode==2 else t
 A=t+2 if mode==2 else I
 B=2*t+1 if mode==2 else 4*I
 C=t if mode==2 else 8*I
 p=nmod_poly(list(map(int,P.coeffs())),13)
 def div(y,d):
  coeff=list(map(int,(y%P).coeffs()))
  assert all(not k%d for k in coeff)
  return R([k//d for k in coeff])
 def down(y,d=1):
  g=(y%P).coeffs()
  assert not any(int(x)%d for x in g)
  return nmod_poly([int(v)//d for v in g],13)
 def up(y):return R(list(map(int,y.coeffs())))
 def inv(y):
  z=up(down(y).xgcd(p)[1])
  for _ in range(7):z=z*(2-z*y)%P
  assert (z*y)%P==I
  return z
 def rat(n,d):return n*pow(d,-1,mod)%mod
 def func(v):
  c,m1,m2,m3,m4,z,u=v
  Z=13*z
  T=-2+13*u
  M=[c*c%P,m1,m2,m3,m4,2*A,I]
  PH=[o]*33
  for i,m in enumerate(M):
   r=m*Z**i*inv(M[0])%P
   for j in range(14): PH[2*j+i]+=r*comb(13,j)*(-1)**(13-j)
  for i in range(13):
   H=rat(13,2*i+1)if i!=6 else 1
   PH[2*i+1]+=T*(H*comb(12,i)*(-1)**(12-i)%mod)
  Y=[-I]+[o]*12+[I]+[o]*3
  for it in range(N+3):
   d=[(PH[13+i]-conv(Y,Y,13+i))*rat(1,2)%P for i in range(17)]
   for i in range(4):d[i]+=d[i+13]
   Y=[(y+dy)%P for y,dy in zip(Y,d)]
  assert all(not (PH[i]-conv(Y,Y,i))%P for i in range(13,30))
  S=[c*Y[j]*Z**(13-j)%P for j in range(14)]
  for i in (1,2,3):
   S.append(div(Y[13+i],13**i)*c*inv(z)**i%P)
  U=[o]*3+[div(conv(Y,Y,i)-PH[i],169)for i in range(3,13)]
  W=[U[i]*Z**(10-i)%P for i in range(11)]+[o,o]
  L,G,d=full([I,A]+S[14::-1],W,mod)
  cond=[S[16]-1,S[15]-A,2*S[14]+A*A-m4+13*Z**2,U[12]*d-Z**2*G[12],U[11]*d-Z*G[11]]
  return [f%P for f in cond+L]
 seed=[C,2*B*C,B*B+2*A*C,2*C+2*A*B,A*A+2*B,5*C*inv(B),4*I]
 seed=[up(down(z)) for z in seed]
 print('start',mode,seed)
 F=func(seed)
 assert not any(down(f)for f in F)
 Jac=[]
 for i in range(7):
  V=func([x+(13 if i==j else 0) for j,x in enumerate(seed)])
  Jac.append([down(f-g,13) for f,g in zip(V,F)])
 J=list(map(list,zip(*Jac)))

 jacdet=det([r[:7]for r in J[:7]])%p
 print("Jacobian determinant",jacdet)
 assert jacdet==(down(2*I) if mode==1 else down(7*t+6))
 def solve(r):
  S=[v+[f] for v,f in zip(J,r)]
  for i in range(7):
   k=next(k for k in range(i,7) if S[k][i])
   S[i],S[k]=S[k],S[i]
   m=S[i][i].xgcd(p)[1]
   S[i]=[x*m%p for x in S[i]]
   for k in range(len(S)):
    if k!=i:S[k]=[(x-S[k][i]*y)%p for x,y in zip(S[k],S[i])]
  return [w[-1]for w in S]
 for k in range(1,N):
  F=func(seed)
  h=solve([down(-f,13**k)for f in F[:7]]+[p*0 if k>7 else down(-f,13**k)for f in F[7:]])
  if k<=7: print("step",k,h)
  if k<7:assert not any(h[7:])
  seed=[x+13**k*up(y) for x,y in zip(seed,h)]

 result=func(seed)
 assert not any(down(x,13**(N-1)) for x in result[:7])
 residual=[down(x,13**7)for x in result[7:]]
 print("Last three rows / 13^7",residual)
 target=[12*I,o,10*I]if mode==1 else [3*t+7,7*I,o]
 assert residual==list(map(down,target))
 return [list(map(int,f.coeffs())) for f in seed]

if __name__=='__main__':
 for mode in (1,2):
  check=direct(mode,run(mode))
  assert check==([(4,0),(0,0),(12,0)]if mode==1 else [(7,3),(7,0),(0,0)])
