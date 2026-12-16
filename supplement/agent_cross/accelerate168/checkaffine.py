"""Check possible coordinate points/lines against the original necessary equations."""
from saturate import branches,read,exceptional,one,zero
from flint import fq_default_poly_ctx,fq_default_ctx,fmpz_mod_poly_ctx
import sys
def necessary(q,A,shift):
 # A stores affine forms in zero or one remaining coordinate.
 assert len(A)==6 and len(A[0]) in (1,2)
 F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(13)(list(map(int,q))),var='a')
 R=fq_default_poly_ctx(F)
 zero=R(0);one=R(1)
 def lift(t):return F(list(map(int,t)))if t else F(0)
 c,d,f,h,v,u=[R([lift(t)for t in coord])for coord in A]
 b=R(F.gen()+shift)
 def conv(x,y,i):
  return sum((x[j]*y[i-j]for j in range(max(0,1+i-len(y)),min(i+1,len(x)))),zero)
 def root(x,n):
  y=[one]
  for i in range(1,n+1):y.append((x[i]-conv(y,y,i))*7)
  return y
 H=[one,one,b,c,d,f,h]
 W=[conv(H,H,i)for i in range(7)]+[v]
 P=W+[zero]*5+[-u*t for t in W]+[zero]*12
 S=root(P,16);B=root(S,8)
 G=[conv(S,S,i)-P[i]for i in range(33)]
 J=[conv(B,B,i)-S[i]for i in range(17)]
 assert all(g==zero for g in G[:17]+J[:9])
 g=-G[19]
 L=[]
 for i in range(4):L.append(G[20+i]-conv(B,L,i))
 E=[G[20+i]-conv(B,L,i)for i in range(10)]
 F0=[J[9],G[17],G[18],L[1]-10*L[0],E[5]-B[1]*E[4]]
 end=g**13-sum((x**13*u**(19-i)for i,x in enumerate(W)),zero)
 F0.append(end)
 def proj(v):
  z=[v[i]-v[0]*B[i]for i in range(6)]
  return [z[2],z[3],z[5]-10*z[4]]
 j=[J[10],J[11],J[13]-10*J[12]]
 e=proj(E[4:]);Q=proj([conv(L,L,i)for i in range(6)])
 F0.append(sum((j[i]*(e[i-2]*Q[i-1]-e[i-1]*Q[i-2])for i in range(3)),zero))
 for i,k in [(0,1),(0,2),(1,2)]:
  def minor(u,v):return u[i]*v[k]-u[k]*v[i]
  F0.append(minor(j,Q)**2-4*minor(j,e)*minor(e,Q))
 # u,v,g nonzero are required. No additional restrictions are used.
 r=zero
 for t in F0:r=r.gcd(t)
 print('closed necessary gcd degree',r.degree())
 for t in (u,v,g):
  if t==zero:return one
  if r==zero:continue
  while (p:=r.gcd(t)).degree()>0:r=r//p
 return r
def check(A,q,B):
 if A is None:print('inconsistent linear constraints');return True
 if not A:print('captured precision insufficient');return False
 if len(A[0])>2:print('more than one parameter remains',len(A[0])-1);return False
 g=necessary(q,A,B)
 print('after open conditions',g,flush=True)
 return g.degree()==0
def plain(F):
 for q,_ in exceptional(F).factor()[1]:
  idx=[i for i,h in enumerate(F[2:8])if not h%q]
  print('factor',q,'undetermined coordinate indices',idx)
  if any(F[i+8]%q for i in idx):yield q,None;continue
  A=[[zero]*(1+len(idx))for i in range(6)]
  for i,row in enumerate(A):
   if i in idx:row[1+idx.index(i)]=one
   else:
    gcd,v,_=F[i+2].xgcd(q);assert gcd==one
    row[0]=(v*F[i+8])%q
  yield q,A
if __name__=='__main__':
 if len(sys.argv)==3:
  final,B=sys.argv[1:];pairs=plain(read(final))
 else:
  initial,final,res,B=sys.argv[1:];pairs=branches(read(initial),read(final),res)
 ok=True
 for q,A in pairs:ok=check(A,q,int(B)) and ok
 if not ok:raise SystemExit(1)
 print('all nonlinear exceptional factors excluded for these necessary equations')
