"""Two-root case at infinity. Check first directions and the two regular charts."""
from verify_square27_unit import coeff
from even_tail13 import red
from flint import nmod_mpoly_ctx,nmod_poly as P,nmod_mat
from verify_triple_d13 import roots
if not __debug__:raise RuntimeError('enable assertions')


def directions():
    T=nmod_mpoly_ctx.get(('r','t','z'),13)
    r,t,z=T.gens();I=r**0;o=0*r
    x=P([0,1],13)
    for a,R,S,u in [(10,-5,-3,13),(11,-3,3,7),(12,-3,3,13)]:
        pt=[coeff(a,i)for i in range(3)]
        v=[sum(b*red(p[j])*z**(26+i-j)for i,(b,p) in enumerate(zip([t,r,I],pt))
               if j<=26+i)for j in range(29)]
        h=roots(v[::-1][:15])[0][::-1]
        F=[sum(h[k]*h[j-k]for k in range(j+1))-v[j] for j in range(14)]
        f,g,w=[F[j].subs({'z':1})for j in (13,12,11)]
        q=f.resultant(g,1).gcd(f.resultant(w,1)).gcd(g.resultant(w,1))
        assert q==(r-R)**u*((r+8)*(r+2)**6 if a==12 else I)
        for m,n in [(R,S)]+([(-2,1),(-8,-7)] if a==12 else []):
            c=o
            for p in (f,g,w):
                c=c.gcd(p.subs({'r':m}))
            assert c==t-n
        assert F[13].subs({'z':0})==8*r**13*(r*r-4*t)
        assert F[11].subs({'z':0})==6*r**13*(r*r-4*t)**2
        j=(a+1)//2;k=14-j;s=1-a%2
        A=x**j*(x-1)**k
        assert all(int(A[i])==int(h[i](R,S,1))for i in range(15))
        def col(p):
            return [int((p%A)[i]) for i in (13,12,11)]
        cols=[col((x-1)**26-1),col(A**2//(x-s)**((k if s else j)+1))]
        if s:cols.append(col(A**2//(x-1)**13))
        assert nmod_mat(cols,13).rank()==len(cols)
        print('a',a,'eliminant',q.factor(),'columns',cols)


def num(q,m):return int(q.p)*pow(int(q.q),-1,m)%m
class Local:
 def __init__(self,a=12,m=169):
  self.a,self.m=a,m
  self.z=P([0,1],m)
  self.I=self.z**0
  self.o=0*self.z
  self.Phi=[[num(coeff(a,i)[j],m) for j in range(33)]for i in range(7)]
 def base(self,b,r,t):
  w=[self.o]*17
  w[14]=self.I
  for i in range(13,-1,-1):
   w[i]=((self.Phi[2][i+14]+r*self.Phi[1][i+14]+t*self.Phi[0][i+14])*self.I-sum(w[k]*w[i+14-k]for k in range(i+1,14)))/2
  return [int((f*b)[0])%13*self.I for f in w[:15]]
 def eval(self,w,z):
  I=self.I;o=0*z
  W=w+[z,z*z]
  C=[sum(W[k]*W[i-k]for k in range(max(0,i-16),min(i,16)+1))for i in range(33)]
  F=[C[i]-sum(C[26+j]*self.Phi[j][i]for j in range(7))for i in range(26)]
  S=[I,I]+[w[i]*z**(14-i)for i in range(14,2,-1)]
  B=[I]
  for i in range(1,9):
   B.append((S[i]-sum(B[k]*B[i-k]for k in range(1,i)))/2)
  def sq(h,i):return sum(h[k]*h[i-k]for k in range(max(0,i-len(h)+1),min(i,len(h)-1)+1))
  J=[sq(B,i)-S[i] for i in range(9,14)]
  def pi(D):
   return [D[2]-D[0]*B[2],D[3]-D[0]*B[3],D[5]-D[0]*B[5]-(D[4]-D[0]*B[4])/4]
  # coefficient vectors for the two high rows
  def high(g):
   L=[]
   for i in range(4):L.append(g[i]-sum(L[j]*B[i-j] for j in range(i)))
   E=[g[i+4]-sum(L[j]*B[i+4-j]for j in range(4) if i+4-j<=8)for i in range(6)]
   return [L[1]-L[0]/4,E[1]-E[0]*B[1]],L,pi(E),pi([sq(L,i)for i in range(6)])
  v=high([I]+[o]*9)[0];u=high([o,I]+[o]*8)[0]
  D=v[0]*u[1]-v[1]*u[0]
  g=[o,o]+[F[j]*z**(10-j)for j in range(10,2,-1)]
  h=high(g)[0]
  k=h[0]*u[1]-h[1]*u[0]
  l=v[0]*h[1]-v[1]*h[0]
  g=[-k,-l]+[D*f for f in g[2:]]
  _,L,e,q=high(g)
  return F[13:26]+[D*F[12]+z*z*k,J[0]],D*F[11]+z*l,[J[1],J[2],J[4]-J[3]/4],e,q,L
 def jac(self,w):
  z=self.z; mat=[]
  for j in range(15):
   W=w[:];W[j]+=z
   mat.append([int(f[1])%13 for f in self.eval(W,self.o)[0]])
  return nmod_mat(mat,13).transpose()

 def check(self,b,r,t):
  w=self.base(b,r,t)
  def eq(v):
   F,G,*_=self.eval(v[:15],v[15])
   return F+[G]
  if r==-2:
   J=self.jac(w)
   assert J.det()
   F=self.eval(w,self.o)[0]
   assert all(int(f[0])%13==0 for f in F)
   e=J.inv()*nmod_mat(15,1,[int(f[0])//13%13 for f in F],13)
   w=[x-int(y)*13 for x,y in zip(w,e.entries())]
   F,G,*_=self.eval(w,self.o)
   assert all(int(f[0])%169==0 for f in F)
   assert int(G[0])%169==13*{6:3,10:2}[b]
   assert self.jac(w)[14,14]
   print('regular square correction',b,int(J.det()),int(G[0])//13%13)
   return
  v=w+[self.o]
  mat=[]
  for j in range(16):
   V=v[:];V[j]+=self.z
   mat.append([int(f[1])%13 for f in eq(V)])
  J=nmod_mat(mat,13).transpose()
  h=J.inv()
  for i in range(1,16):
   m=13**i
   e=[int(f[0]) for f in eq(v)]
   assert all(f%m==0 for f in e)
   b0=h*nmod_mat(16,1,[f//m%13 for f in e],13)
   v=[p-int(c)*m for p,c in zip(v,b0.entries())]
  assert all(not f for f in eq(v))
  out=self.eval(v[:15],v[15])
  j,e,q=out[2:5]
  d=sum(j[i]*(e[i-2]*q[i-1]-e[i-1]*q[i-2])for i in range(3))
  assert int(v[15][0])%169==13*{6:6,10:10}[b]
  if b==6:assert int(d[0])%13==7
  if b==10:assert int(d[0])==2*13**15
  print('isolated lift',b,int(J.det()),int(d[0])%13 if b==6 else int(d[0])//13**15)


if __name__=='__main__':
 directions()
 for b in (6,10):
  Local().check(b,-2,1)
  Local(m=13**16).check(b,-8,-7)

