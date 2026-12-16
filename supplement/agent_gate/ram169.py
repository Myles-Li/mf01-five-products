"""The remaining valuation 1/8 direction over pi^8=13/11."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.deep169 import det,conv,full
from agent_gate.direct169ram import direct
from flint import fmpz_mod_poly_ctx
if not __debug__:
 raise RuntimeError("enable assertions")
from math import comb
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
def scaled():
    T=fmpq_mpoly_ctx.get(('m','n','u','w'))
    m,n,u,w=T.gens();o=m*0;one=o+1
    P=[o]*33
    for i,c in enumerate((one,m,n,w)):
        for j in range(14):
            P[2*j+i]+=(-1)**(13-j)*comb(13,j)*c
    for i in range(13):
        P[2*i+1]-=(2*one-u)*(-1)**(12-i)*comb(12,i)*13/(2*i+1)
    def part(f,w):return T.from_dict({t:c for t,c in f.to_dict().items()if t[0]+2*t[1]+t[2]+3*t[3]==w})
    Y=[o]*17
    def sq(j):return sum((Y[i]*Y[j-i]for i in range(max(0,j-16),min(j,16)+1)),o)
    Y[13]=one
    for j in range(12,-1,-1):Y[j]=(part(P[13+j],0)-sq(13+j))/2
    assert not any(part(sq(j)-P[j],0)for j in range(13,30))
    A=fmpq_mat([[2*Y[j-i](0,0,0,0)if 0<=j-i<=16 else 0 for i in range(17)]for j in range(13,30)]).inv()
    for k in (1,2,3):
        g=[part(P[j]-sq(j),k)for j in range(13,30)]
        for i in range(17):Y[i]+=sum(A[i,j]*g[j]for j in range(17))
    assert not any(part(sq(j)-P[j],k) for j in range(13,30)for k in range(3))
    def val(v):
        assert v.q%13!=0
        return int(v.p)*pow(int(v.q),-1,13)%13
    return [val((sq(j)-P[j]).to_dict().get((0,0,0,1),fmpq(0))/13)for j in (12,11,10,9)]

def run(N=32):
 digits=N//8+3
 mod=13**digits
 R=fmpz_mod_poly_ctx(mod)
 t=R.gen();I=R([1]);o=R([0]);A=I
 P=t**8-(13*pow(11,-1,mod)%mod)
 def div(y,d):
  coeff=list(map(int,(y%P).coeffs()))
  out=[0]*8
  for i,c in enumerate(coeff):
   k=(d-i+7)//8
   assert not c%(13**k)
   out[(i-d)%8]=(c//(13**k))*11**k
  return R(out)
 def down(y,d=0):
  return int(div(y,d)[0])%13
 def inv(y):
  z=I*pow(down(y),-1,13)
  for _ in range(8):z=z*(2-z*y)%P
  assert (z*y)%P==I
  return z
 def rat(n,d):return n*pow(d,-1,mod)%mod
 def func(v):
  c,m1,m2,m3,m4,z,u=v
  Z=t*z
  m1=t*t*m1
  T=-2+t*t*u
  M=[c*c%P,m1,m2,m3,m4,2*A,I]
  PH=[o]*33
  for i,m in enumerate(M):
   r=m*Z**i*inv(M[0])%P
   for j in range(14): PH[2*j+i]+=r*comb(13,j)*(-1)**(13-j)
  for i in range(13):
   H=rat(13,2*i+1)if i!=6 else 1
   PH[2*i+1]+=T*(H*comb(12,i)*(-1)**(12-i)%mod)
  Y=[-I]+[o]*12+[I]+[o]*3
  for it in range(8*digits):
   d=[(PH[13+i]-conv(Y,Y,13+i))*rat(1,2)%P for i in range(17)]
   for i in range(4):d[i]+=d[i+13]
   Y=[(y+dy)%P for y,dy in zip(Y,d)]
  assert all(not (PH[i]-conv(Y,Y,i))%P for i in range(13,30))
  S=[c*Y[j]*Z**(13-j)%P for j in range(14)]
  for i in (1,2,3):
   S.append(div(Y[13+i],i)*c*inv(z)**i%P)

  U=[o]*3+[div(conv(Y,Y,i)-PH[i],min(i,10)if i!=11 else 11)for i in range(3,13)]
  W=[U[i]*inv(z)**i%P for i in range(11)]+[o,o]
  L,G,d=full([I,A]+S[14::-1],W,mod)
  cond=[S[16]-1,S[15]-A,2*S[14]+A*A-m4+13*Z**2,U[12]*d-t*t*z**12*G[12],U[11]*d-z**11*G[11]]
  return [f%P for f in cond+L]
 seed=[x*I for x in (11,4,9,9,1,1,5)]
 F=func(seed)
 assert not any(down(f)for f in F)
 Jac=[]
 for i in range(7):
  V=func([x+(t if i==j else o) for j,x in enumerate(seed)])
  Jac.append([down(f-g,1) for f,g in zip(V,F)])
 J=list(map(list,zip(*Jac)))
 assert det([r[:7]for r in J[:7]])%13==2
 def solve(r):
  S=[v+[f] for v,f in zip(J,r)]
  for i in range(7):
   k=next(k for k in range(i,7) if S[k][i])
   S[i],S[k]=S[k],S[i]
   m=pow(S[i][i],-1,13)
   S[i]=[x*m%13 for x in S[i]]
   for k in range(len(S)):
    if k!=i:S[k]=[(x-S[k][i]*y)%13 for x,y in zip(S[k],S[i])]
  return [w[-1]for w in S]
 for k in range(1,N):
  F=func(seed)
  h=solve([down(-f,k)for f in F[:7]]+[down(-f,k)if k<=7 else 0 for f in F[7:]])
  if k<=7:print(k,h)
  if k<7:assert not any(h[7:])
  seed=[(x+t**k*y)%P for x,y in zip(seed,h)]

 F=func(seed)
 assert [down(f,7)for f in F[7:]]==[8,2,8]
 return [list(map(int,x.coeffs()))for x in seed]
if __name__=='__main__':
 assert scaled()==[0,6,0,8]
 assert direct(run(40))==[7,5,7]
