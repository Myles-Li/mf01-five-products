"""Second chart: actual h1..h6, and C6=C7=0 to restrict the G line."""
from finite168u import *
from itertools import combinations
w=(1,2,3,4,5,6,7,13)
def wt(f):
 if not f:return -999
 return sum(x*y for x,y in zip(f.monoms()[0],w))
def setup_h(extended=0):
 Q=nmod_mpoly_ctx.get(tuple('abcdfhvu'),13)
 a,b,c,d,f,h,v,u=Q.gens()
 o=a*0;I=a**0;beta=a/4
 he=[I,a,b,c,d,f,h]
 W=prod(he,he,6)+[v]
 P=W+[o]*5+[-u*y for y in W]+[o]*12
 H=root(P,16); B=root(H,8)
 G=[conv(H,H,i)-P[i]for i in range(33)]
 J=[conv(B,B,i)-H[i]for i in range(9,14)]
 j=[J[1],J[2],J[4]-beta*J[3]]
 col=[I,W[1],W[3]-beta*W[2]]
 def data(pr):
  p,s,r=pr
  L=[p,beta*p,s-(B[2]+B[1]*beta)*p]
  L.append(r-conv(B,L,3))
  Y=[o]+prod(B,L,3)
  def coeff(i):
   return sum(((7+2*i-3*k)*Y[k]*H[i-k]for k in range(1,min(i+1,len(Y)))),o)
  m=-coeff(5)/2
  E=m-conv(B,L,4)
  Y=[o]+prod(B,L+[E],5)+[o]
  assert not coeff(5)
  C=[coeff(i)for i in range(5)]
  def diff(i):
   return -conv(H,C,i)-sum(((6+i-2*k)*W[k]*Y[i-k]for k in range(max(0,i-len(Y)+1),min(7,i)+1)),o)
  for i in range(8,14):
   Y.append(diff(i)/(i-7))
   assert not diff(i)
  psi=-diff(14)/7
  rows=[coeff(6),coeff(7)]
  rows+=[diff(i)+(34-i)*W[i-14]*psi for i in range(15,21)]
  rows+=[(1 if i==0 else 2)*C[4]*H[16-i]-v*Y[13-i]-psi*W[6-i]for i in (0,1)]
  T=[o]+prod(B,L+[E],12)
  def pi(X):return [X[7],X[8],X[10]-beta*X[9]]
  A=pi([x-y for x,y in zip(Y,T)])
  return rows,[v*x+psi*y for x,y in zip(A,col)],A,L,C,Y,psi
 sols=[data([I if i==j0 else o for i in range(3)])for j0 in range(3)]
 M=list(zip(*(r[0]for r in sols)))
 def cross(x,y):return [x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]]
 def dot(x,y):return sum((f*g for f,g in zip(x,y)),o)
 def det(x,y):return x[0]*y[1]-x[1]*y[0]
 vet=cross(M[0],M[1])
 def proj(K):
  return [K[1]-K[0]*col[1],K[2]-K[0]*col[2]]
 def layer(z):
  rows,e,A,L,C,Y,psi=data(z)
  p=prod(L,L,5);q=[p[i]-p[0]*B[i]for i in (2,3,4,5)]
  q=[q[0],q[1],q[3]-beta*q[2]]
  return e,A,q
 F=[J[0],*G[17:20],G[21]-3*beta*G[20]]
 nom=[G[20],G[22],G[23]]
 rows,e,A,L,C,Y,psi=data(nom)
 F+=[G[24]-Y[5],G[25]-Y[6],v*H[16]-C[4],v*G[26]-psi]
 F+=rows[:2]
 F+=cross(vet,nom)
 if extended>0:F+=rows[2:]
 for i,j0,k in combinations(range(len(M)),3):
  if i>0 or (j0>1 and extended==0):continue
  p=dot(cross(M[i],M[j0]),M[k])
  if not p:continue
  for x in (u,v,a):
   while not p%x:p=p//x
  if wt(p)<=40:F.append(p)
 e,A,q=layer(vet)
 F+=[dot(j,cross(e,q)),det(proj(j),proj(q))**2-4*det(proj(j),proj(A))*det(proj(A),proj(q))]
 return Q,[p for p in F if p],vet
def export(name='agent_cross/hchart.txt',extended=0):
 Q,F,vet=setup_h(extended)
 a,b,c,d,f,h,v,u=Q.gens()
 he=[a**0,a,b,c,d,f,h]
 W=prod(he,he,6)+[v]
 P=W+[0*a]*5+[-u*y for y in W]+[0*a]*12
 H=root(P,16)
 D=conv(H,H,20)-P[20]
 with open(name,'w')as out:
  F.append(sum(W[i]**13*u**(7-i) for i in range(8)))
  print(len(F),file=out)
  for p in F+[D]:
   n=wt(p);print(n,len(p),file=out)
   for mon,val in p.to_dict().items():
    assert sum(x*y for x,y in zip(w,mon))==n
    print(*mon[2:],mon[1],int(val),file=out)
 print('written',name,len(F),len(D))


if __name__=='__main__':export()

