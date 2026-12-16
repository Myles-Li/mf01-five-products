"""Linear rank test over the residue field for all three scores, from the raw gate."""
from flint import nmod_mat,nmod_poly,nmod_mpoly_ctx
from random import Random
if not __debug__: raise RuntimeError("enable assertions")
def gate(C,L):
 # Coefficients from highest powers first: C = [1,B7,...,B3], L=[L4,L3,L2,L1].
 r,_,s,t=L
 p=(C[2]-(C[1]/2)**2)/2
 c=C[1]/2
 Q=[sum((L[i]*L[n-i]for i in range(max(0,n-3),min(3,n)+1)),0*r)-r*r*C[n]for n in range(6)]
 q=[Q[2],Q[3],Q[5]-c*Q[4]]
 U=[2*s-2*r*p, 2*t+2*c*s-r*C[3], -2*c*c*t-r*(C[5]-c*C[4])]
 V=[r*0,r*0,2*t-c*s]
 return q,U,V
def linear(r,s,j,h,U,V):
 out=[]
 for a,b,u,v in zip(j,h,U,V):
  out.extend([[2*a,-2*b,u,v,0,0,0],[0,a*r,-2*b,0,u,v,0],[0,a*s,0,-2*b,0,u,v]])
 out.extend([[0,0,s,-r,0,0,0],[0,0,0,0,s,-r,0],[0,0,0,0,0,s,-r]])
 return out
def symbolic():
 R=nmod_mpoly_ctx.get(tuple('abcdefghi'),13)
 a,b,c,d,e,r,s,t,w=R.gens()
 q,U,V=gate([a**0,a,b,c,d,e],[r,a*r/2,s,t])
 assert all(x==r*y+s*z for x,y,z in zip(q,U,V))
 rowweights=(10,11,13); weights=(1,2,3,4,5,20,22,23,16)
 for i in range(3):
  for f,deg in [(q[i],32+rowweights[i]),(U[i],12+rowweights[i]),(V[i],10+rowweights[i])]:
   assert all(sum(j*k for j,k in zip(m,weights))==deg for m in f.monoms())
 print('identity q = r U + s V, weights OK')
def numeric():
 rnd=Random(170176180)
 def v():return rnd.randrange(13)
 def vect():return [v()for _ in range(3)]
 def mat(a):return nmod_mat(a,13)
 def sub(h,k,t):return [(2*t*x+z*pow(2*t,-1,13))*7%13 for x,z in zip(h,k)]
 stats={};checked=0
 for i in range(2800):
  r,s=v(),v()
  if i%4==0:r=0
  if i%4==1:s=0
  if r==s==0:continue
  a,b,c,d,e=v(),v(),v(),v(),v()
  t=v()
  C=[nmod_poly([x],13)for x in (1,a,b,c,d,e)]
  L=[nmod_poly([x],13)for x in (r,7*a*r,s,t)]
  q,U,V=([int(z[0])for z in x]for x in gate(C,L))
  j,h=vect(),vect()
  if i%7 in (0,1):h=sub(j,q,rnd.randrange(1,13))
  if i%7==2:j=[0]*3
  if i%7==3:j=q[:]; h=[2*u for u in j]
  rows=linear(r,s,j,h,U,V)
  rank=mat(rows).rank()
  B=mat([[1,0,0,0],[0,1,0,0],[0,0,r,0],[0,0,s,0],[0,0,0,r*r],[0,0,0,r*s],[0,0,0,s*s]])
  assert B.rank()==4 and rank==(mat(rows)*B).rank()+3
  pol=[nmod_poly([z,-4*b,4*a],13) for a,b,z in zip(j,h,q)]
  H=pol[0].gcd(pol[1]).gcd(pol[2])
  assert (rank<7)==(not any(j) or H.degree()!=0)
  stats[rank]=stats.get(rank,0)+1
  checked+=1
 print(checked,stats)
def shorter():
 from verify_ordinary27_recover import pencil,degree,root
 from verify_ordinary27_zero import wt
 for k in range(1,4):
  T,F,P,W,C,L,J,E,q,A,B,s,t,K7,D7=pencil(k)
  z,a,b,c,d,e,g=T.gens()
  H=root(P,16)
  assert all(not w%z**2 for w in W[7:])
  numerator=sum((3*i-44)*W[i]*H[22-i]/4 for i in range(7,k+7))
  assert numerator==s[3] and not numerator%z**2
  alpha=numerator//z**2
  assert degree(alpha)==20 and t[3]==(C[2]-(C[1]/2)**2)/2
  print('shorter column weights checked for k',k)
 r,t,z,p,c,h,l=nmod_mpoly_ctx.get(tuple('rtzpchl'),13).gens()
 d=z**2
 s=p*r+d*h
 D=2*t-c*s
 U=-2*c*c*t-r*l
 assert r*(U+p*D)+h*(d*D)==r*U+s*D
 print('second generator change verified')
if __name__=='__main__':
 symbolic()
 numeric()
 shorter()

