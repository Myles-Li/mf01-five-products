"""Low repeated root at the collision of both endpoints. Direct rational expansion."""
from flint import nmod_poly, fmpq_poly,nmod_mat,ctx
ctx.threads=1
if not __debug__:raise RuntimeError()
def check():
 q=fmpq_poly([0,1]);v=q**0
 P=[v,-2*v,q]+[q*0]*14
 W=[v]
 for i in range(1,8):
  W.append((P[i]-sum(W[j]*W[i-j]for j in range(1,i)))/2)
 def red(r):return int(r.p)*pow(int(r.q),-1,13)%13
 F=[sum(W[j]*W[i-j]for j in range(i-7,8))for i in range(8,15)]
 X=nmod_poly([0,1],13)
 def cv(p):return nmod_poly([red(v)for v in p],13)
 assert cv(F[0]).gcd(cv(F[1]))==X*(X-1)
 assert cv(F[0])==8*(X-1)*X*((X-1)**2+(X-1)+8)
 assert cv(F[1])==9*X*(X-3)*(X-1)**2
 for f in F[:5]:assert red(f[0])==0
 assert [[red(f[0]/13),red(f[1])]for f in F[:2]]==[[6,1],[4,12]]
 assert red(F[5][0])==11
 print('truncation coefficients at f6, f5, f1 OK')
 C=[(X-1)**14*(X+1)**j%(X**2-1)**7 for j in (6,5,1)]
 M=nmod_mat([[f[j]for f in C]for j in [11,9]],13)
 assert M==nmod_mat([[1,12,5],[4,6,9]],13)
 assert M.rank()==2 and not M*nmod_mat([[0],[5],[1]],13)
 P=5*C[1]+C[2]
 assert [int(P[j])for j in (12,10,7,5)]==[6,10,10,8]
 assert int(P[10]*P[7]-2*P[12]*P[5])==4
 print('three-column null vector and last residual OK')
if __name__=='__main__':check()

def checkhigh():
 q=fmpq_poly([0,1]);v=q**0
 P=[v,-2*v,q]+[q*0]*14
 W=[v]
 for i in range(1,9):
  W.append((P[i]-sum(W[j]*W[i-j]for j in range(1,i)))/2)
 def red(r):return int(r.p)*pow(int(r.q),-1,13)%13
 F=[sum(W[j]*W[i-j]for j in range(i-8,9))for i in range(9,17)]
 X=nmod_poly([0,1],13)
 def cv(p):return nmod_poly([red(v)for v in p],13)
 assert cv(F[0]).gcd(cv(F[1]))==X**2*(X-1)
 assert cv(F[0])==4*(X-1)*(X+2)*X**2
 assert cv(F[1])==10*X**2*(X+6)*(X-1)**2
 for f in F[:4]:assert red(f[0])==red(f[1])==0
 assert [[red(f[0]/13),red(f[2])]for f in F[:2]]==[[10,5],[7,8]]
 assert red(F[4][0])==11
 print('truncation coefficients at f7, f6, f3 OK')
 C=[(X-5)**12*(X-6)**j%((X-6)**8*(X-5)**6) for j in (7,6,3)]
 M=nmod_mat([[f[11]for f in C],[f[9]+3*f[12]for f in C]],13)
 assert M==nmod_mat([[12,6,6],[7,3,10]],13)
 assert M.rank()==2 and not M*nmod_mat([[-7],[0],[1]],13)
 P=C[2]-7*C[0]
 i,j,k,l,n,c=[P[a]for a in [12,10,8,7,5]]+[6]
 assert int(i)==3 and int(4*c*i*k-3*c*j**2-10*i*n+5*j*l)==10
 print('high collision, terminal residual 10')
if __name__=='__main__':checkhigh()
