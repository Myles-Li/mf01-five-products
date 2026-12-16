"""Direct truncated computations to cross-check the projected first variations."""
if not __debug__:raise RuntimeError("enable assertions")
from verify_square27_unit import coeff
from verify_inner27 import num
from flint import nmod_poly as P,nmod_mat
from math import comb
def conv(f,g):
 return [sum(f[i]*g[j-i]for i in range(max(0,j+1-len(g)),min(len(f),j+1)))for j in range(len(f)+len(g)-1)]
def direct(a,d0,h):
 # h takes the ratio 13/t^k in the residue field.
 m=169; t=P([0,1],m);I=t**0;O=0*t
 f=[[num(coeff(a,i)[j],m) for j in range(26)] for i in range(7)]
 D=[I,d0*t,7*t*t]
 def solve(B,u):
  lo=B[:12]
  A=[I,B[12],I]
  U=A
  for j in range(6):U=conv(U,A)
  W=lo+conv(U,D)[12:]
  C=conv(W,W)
  q=[C[j]-sum(f[i][j]*C[26+i]*u**(26+i-j) for i in range(7))for j in range(26)]
  if a==12:
   e=sum(i*C[26+i]*u**(i-1)for i in range(1,7))-12*u**11
  else:e=B[12]-(int(a==10)+6*int(a==11)-2*d0)*u
  return q[14:]+[e],q
 B=[I*(comb(7,j//2)if j%2==0 else 0)for j in range(12)]+[O]
 # derivative w.r.t. all unknowns at t=0
 cols=[]
 for i in range(13):
  c=B[:];c[i]+=t
  # D(t) terms are frozen by subtracting common variation
  cols.append([(int(x[1])-int(y[1]))%13 for x,y in zip(solve(c,O)[0],solve(B,O)[0])])
 J=nmod_mat(cols,13).transpose().inv()
 k=14 if a==12 else 4
 end=k if a==12 else k+1
 for step,stop in [(1,end),(13,end-k)]:
  for j in range(stop+1):
   v=[int(x[j]) for x in solve(B,t)[0]]
   assert all(x%step==0 for x in v)
   u=J*nmod_mat(13,1,[x//step%13 for x in v],13)
   B=[c-int(q)*step*t**j for c,q in zip(B,u.entries())]
 F,q=solve(B,t)
 for g in F:
  assert all(int(g[i])%13==0 for i in range(end+1))
  assert all(int(g[i])==0 for i in range(end-k+1))
 def at(j):
  return [(int(g[j])+(h*int(g[j-k])//13 if j>=k else 0))%13 for g in q[7:14][::-1]]
 if a==12:
  assert int(B[12][1])%13==8
  assert at(13)==[0,0,0,0,5,0,6]
  assert at(14)==[0,0,0,6,0,8,0]
 else:
  assert at(4)==[0,0,0,11*h%13,0,2*h%13,0]
  assert (6*at(5)[0]+at(5)[2])%13==h*({10:10,11:9}[a]+6*d0)%13
 print("direct inner calculation checked",a,d0)
if __name__=="__main__":
 for a,y in [(10,7),(11,4)]:
  for d in (0,1,9,12):direct(a,d,y*pow(5,-1,13)%13)
 direct(12,8,8)
