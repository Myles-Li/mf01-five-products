"""Second check of the finite separated triple-root terminal obstruction.
Arithmetic in Z/(13^4)[X] modulo X^3=13/4. Powers of y in ascending order.
"""
from flint import nmod_poly,nmod_mat,ctx
if not __debug__:raise RuntimeError('assertions required')
ctx.threads=1
p=13;m=p**4
x=nmod_poly([0,1],m);zero=0*x;one=x**0
modulus=x**3-13*pow(4,-1,m)
def red(f):return f%modulus
def times(*L):
 t=one
 for f in L:t=red(t*f)
 return t
def mul(u,v):
 t=[zero]*(len(u)+len(v)-1)
 for i,a in enumerate(u):
  if a:
   for j,b in enumerate(v):
    if b:t[i+j]+=a*b
 return [red(z)for z in t]
def add(u,v,scale=1):
 return [red((u[i]if i<len(u)else zero)+scale*(v[i]if i<len(v)else zero))for i in range(max(len(u),len(v)))]
def shift(u,b):
 v=[]
 for a in u[::-1]:v=add(mul(v,[b,one])if v else [],[a])
 return v
def radical(u,k):
 # If W^k=U, then kUW'=WU'. Reverse only within this function.
 U=u[::-1]
 assert U[0]==one
 W=[one]
 for j in range(1,(len(U)-1)//k+1):
  r=sum(((i-k*(j-i))*U[i]*W[j-i]for i in range(1,j+1)),zero)
  if j%13:W.append(red(r*pow(k*j,-1,m)))
  else:
   L=W
   for _ in range(k-1):L=mul(L,W)
   W.append(red((U[j]-L[j])*pow(k,-1,m)))
 return W[::-1]
def make_point(l):
 return {3:[11,1,3,10,4,5,6,12],9:[9,8,9,10,4,7,11,12]}[l]
def values(l,change):
 b=make_point(l)
 a,c,f,d,_,r,g,w=[t*one+e*x for t,e in zip(b,change)]
 s=red(x+change[4]*x**2)
 h=times(s,r)
 g=times(s,s,s,s,g)
 w=times(s,s,s,s,s,s,w)
 left=shift([s,times(s,a),zero,one],-one)
 right=shift([-times(s,f),times(s,c),zero,one],one)
 M=mul(left,right)
 M[5]+=26*h
 pow2=[d-1,zero,one]
 k=[one]
 for _ in range(12):k=mul(k,pow2)
 u=[zero]
 for j,q in enumerate(k):
  if j==12:u.append(q)
  else:u.append(q*(13*pow(j+1,-1,m)))
 P=add(mul(shift(mul(k,pow2),-h),M),mul([g],shift(u,-h)))
 assert len(P)==33 and not P[31]
 S=radical(P,2);B=radical(P,4)
 G=add(mul(S,S),P,-1);J=add(mul(B,B),S,-1)
 assert not any(G[16:]) and not any(J[8:]) and not B[7]
 E=G[:13]
 L=[zero]*5
 for i in range(4,0,-1):
  L[i]=E[8+i]
  E=add(E,[zero]*i+mul([L[i]],B),-1)
 def proj(Q):return [red(Q[i]-Q[8]*B[i])for i in (6,5,3)]
 e=proj(E)
 F=[J[7],G[15],G[14]]+[red(q-k*pow(8,-1,m)*G[15])for q,k in zip([G[13],L[3],E[7]],[9,12,8])]
 L[1]=red(L[1]-2*pow(8,-1,m)*G[15])
 L[3]=zero
 Q=proj(mul(L,L))
 for i,u,v in zip((6,5,3),Q,e):
  F.append(red(u+4*times(w,w,J[i])-4*times(w,v)))
 def digit(g,j):
  a,b=divmod(j,3)
  return (int(g[b])//(p**a)*4**a)%p
 out=[]
 for g,j in zip(F,[2,3,3,4,4,4,6,7,7]):
  assert all(digit(g,i)==0 for i in range(j+1))
  out.append(digit(g,j+1))
 return out
def audit(l):
 rhs=values(l,[0]*8)
 R=[]
 for j in range(8):
  W=values(l,[int(i==j)for i in range(8)])
  R.append([(a-b)%13 for a,b in zip(W,rhs)])
 V=nmod_mat(R+[rhs],13)
 print(l,rhs,'det',V.det())
 assert rhs=={3:[12,1,0,9,5,8,10,5,9],9:[1,4,0,12,11,2,12,11,12]}[l]
 assert int(V.det())=={3:10,9:9}[l]
 return V
if __name__=="__main__":
 for l in (3,9):audit(l)

