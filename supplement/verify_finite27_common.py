"""Common regular shape X^2(X-1)^4. All primary computations are over F_13."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as P, nmod_mat as Mat
from math import comb
X=P([0,1],13);Y=X-1;T=X+1;M=X**2*Y**4;S=X**14*Y**2;B=X**7*Y
W=sum(X**(2*i)*((-1)**(13-i)*comb(13,i)//13)for i in range(1,13))*M
R=[T**(13-i)for i in (1,2,3)]
def pi(G):return [G[6],G[5],G[3]+G[4]*7]
def high(g):
 L,E=divmod(g,B);L=L-L[0]
 return [L[3]+L[4]*7,E[7]],L
def q(L):return pi(L*L%B)
def summ(g):return sum((v*w for v,w in zip(g,(-W,)+tuple(R))),0*X)%X**13
def gate(g):
 a,l=high(g);v=q(l)
 k=pi(M)
 return a,l,v,[v[i]-k[i]*v[0]for i in [1,2]]
def proj(f):return [f[7]]+pi(f)
def ss(F):
 # 2 X^14 Y^2 H = [14..25]F
 return (F//X**14*(2*Y**2).xgcd(X**12)[1])%X**12
def jj(A):return proj((-A)%B)
def col(g):
 A,B1,C,D=g
 G=summ(g)
 V=ss(A*W+X**13*(B1*R[0]+C*R[1]+D*R[2]))
 k=[int(q)for q in gate(G)[0]]
 e=-A*(W%X**13).derivative()(1)-B1*pow(4,-1,13)-C*pow(4,-1,13)-D*3*pow(16,-1,13)
 return k+[int(e)],list(map(int,jj(V))),V
cols=[[int(i==j)for i in range(4)]for j in range(4)]
A=[col(g)[0]for g in cols]

def main():
 assert A==[[6,11,5],[7,0,3],[1,3,3],[0,7,12]]
 assert pi(M)==[1,9,12]
 F0=X**11+4*X**12
 assert high(F0)[0]==[7,5]
 for i,(v,dq) in enumerate([([12,4,5,0,0],[1,11]),([0,8,6,1,0],[1,4]),([0,12,5,10,1],[9,0])],1):
  g=v[0]*F0+summ(v[1:])
  rows,L,q0,dq0=gate(g)
  assert rows==[0,0] and dq0==dq
  sub=([[7,5],A[0][:2],A[1][:2]]if i==1 else [f[:i]for f in A[:i+1]])
  H=Mat(sub,13).transpose()
  assert H.rank()==max(i,2)
  assert not (H*Mat(max(i,2)+1,1,v[:3]if i==1 else v[1:i+2],13)).rank()
  print("r",i,"kernel",v,"q",q0,"obstruction",dq)
 assert Mat([f[:2]for f in A[:2]],13).rank()==2
 assert col([8,6,1,0])[0]==[0,0,9]
 v=[12,5,10,1]
 constraints,j,H=col(v)
 assert constraints==[0,0,0] and j==[5,8,9,9] and H(1)==4
 assert jj(X*Y**2)==[0,0,0,12]
 assert jj(B//Y)==[12,0,0,0] and jj(B//X)==[12,1,0,0]
 gamma=-v[0]*W[13]-sum(v[1:])
 value=-2*(summ(v)(1)-sum(v[i]*pow(2,-i,13)for i in (1,2,3)))
 assert gamma==3 and value==8
 print("gamma from degree 13 and endpoint value",gamma,value)
 # Second Taylor coefficient required directly by the endpoint
 g=summ(v)(X+1)[2]
 h=sum(v[i]*comb(i+1,2)*pow(2,-i-2,13)for i in range(1,4))
 assert g-h==5 and 2*(12+H(1))==6
 print('second endpoint coefficient',g-h,'vs',2*(12+H(1)))
def reference():
 from flint import nmod_mpoly_ctx
 C=nmod_mpoly_ctx.get(('X','u','delta'),13)
 x,u,d=C.gens()
 z=x+u/2;Z=z*z+d;a=(u/2)**13
 L=Z**7-a*z
 assert L**2==(x**26+d**13)*Z-a*a*d-2*a*d*Z*z*sum(Z**(5-i)*z**(2*i)for i in range(6))
 F=z**7+7*d*z**5/2+35*d**2*z**3/8+35*d**3*z/16
 assert not (F**2-Z**7+4*d**4*z**6)%d**5
 print('two polynomial identities OK')
if __name__=='__main__':main();reference()
