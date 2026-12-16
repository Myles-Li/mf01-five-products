"""13-adic translations, square directions and triple powers via Hermite polynomials.
Run from MF-01. Apart from audit_27coeff, no project imports.
"""
from audit_27coeff import *
from flint import fmpq_mat,nmod_mat,nmod_poly,fmpq_mpoly_ctx
def nred(g,k=1):return nmod_poly([red(v/k)for v in g.coeffs()],13)
def shifted(a):
 # y^(32-i) is the prescribed top, y=(y-h)+h. Homogeneous in h,z, so set z=1 here.
 C=basis(a)
 h=x
 R={}
 R6={}
 for i in range(7):
  m=32-i
  for j in range(7,32):
   n=32-j
   s=0*h
   for k in range(26,m+1):
    for v in range(n,k+1):
     if C[k-26][v]:
      s+=comb(m,k)*comb(v,n)*C[k-26][v]*(-1)**(v-n)*h**(m-k+v-n)
   assert s.degree()<=j-i
   R[j,i]=s
   # Verify endpoint jets exactly by specializing h at j-i+1 distinct integers.
   assert all(int(c.q)%13 for c in s.coeffs())
  for u in range(33):
   f=x**m+sum(R[j,i](u)*x**(32-j)for j in range(7,32))
   assert not (f-f(u))%(x-u)**a and not (f-f(u+1))%(x-u-1)**(27-a)
 y=nmod_poly([0,1],13)
 H=-2*y**13-1
 def tail(j,i):
  p=nred(R[j,i])
  if j-i==13:p-=H
  if j-i==26:p-=y**26
  if (j,i)==(19,6):p+=1
  return p
 for j in range(8,30):
  b=tail(j,5)/tail(7,5)[0]
  assert tail(7,5).degree()==0 and b.degree()<=j-7
  for i in (0,2,3,4,6):
   v=tail(j,i)-b*tail(7,i)
   assert not v if i==6 else v.degree()<=max(-1,j-i-(13 if a==12 else 4))
   if j==i+13 and a==12:assert not v
   if i==4 and j in (8,9):
    assert v==({10:(7,y+5),11:(4,8*y),12:(0,0)}[a][j-8])
 if a==12:
  p=nred(R[9,6]-h*h*R[7,6],13)
  assert p==10*y**3
  # The fourfold zero of EVENFOUR27 after division by 13.
  U=y+1
  v=[]
  for j in (9,11,13,15,17,21,23,25,27,29):
   def T(i):
    if j>19:return R[7,4]*R[j,i]-R[j,4]*R[7,i]
    return R[j,i]-h**(j-7)*R[7,i]+(2*(h+fmpq(1,2))**13 if j==i+13 else 0)
   A,B,C,D=[T(i)for i in (6,4,2,0)]
   g=nred(A*(h+1)**4-2*B*(h+1)**2+C,13)
   f=nred(2*A*(h+1)**6-3*B*(h+1)**4+D,13)
   e=y+7
   assert not g%e**4 and not f%e**4
   if j<13:v.append([int(nred(A,13)(6)),int((g//e**4)(6))])
  assert v==[[2,3],[11,8]]
  print('fourth-order reflection matrix',v)
 print('translated Hermite tails through q31 and triple divisibilities checked',a)
 return R
def pi(G,B):
 r=G%B
 return [r[6],r[5],r[3]-B[7]*r[4]/2]
def sqrows(S,B,G):
 G=G%S
 L,E=divmod(G,B)
 return [G[15],G[14],G[13],L[3]-B[7]*L[4]/2,E[7]]+pi(E,B)+pi((L-L[0])**2,B)
def square():
 # Directly recompute all finite square kernel shapes.
 for a in (10,11,12):
  P0=basis(a)[0]
  Y=x-1
  for n,l,r,kernel in [
      (6,[7,8],[11,12,13],[0,2,12,6,6,12]) if a==10 else
      (6,[7],[11,12,13,14],[0,3,3,3,4,1]) if a==11 else
      (6,[],[11,12,13,14,15],[0,9,11,10,6,3]),
      (8,[9,10,11,12,13],[],[11,1,10,3,9,1]) if a==11 else
      (8,[9,10,11,12,13],[9,13],None) if a==12 else (0,[],[],[])]:
   if not n:continue
   S=x**n*Y**(16-n);B=x**(n//2)*Y**(8-n//2)
   cols=[P0]+[S*S//x**i for i in l]+[S*S//Y**i for i in r]
   M=nmod_mat([[red(u)for u in sqrows(S,B,g)[:5]]for g in cols],13).transpose()
   assert M.rank()==5
   if kernel:
    assert not (M*nmod_mat([[u]for u in kernel],13)).rank()
   else:
    V=nmod_mat([[6,5,0],[-1,-1,0],[-2,-4,0],[1,0,0],[0,1,0],[0,0,1],[11,5,0],[10,4,-1]],13)
    assert not (M*V).rank() and V.rank()==3
 print('five-row kernels: 3 variants of 12/20 and 2 variants of 16/16')
 # Rational cancellation and derivative at the 180 order-12 chart.
 P0=basis(12)[0]
 S=x**8*Y**8;B=x**4*Y**4
 T=lambda i:S*S//Y**i; D=lambda i:S*S//x**i
 g=[P0,T(9),D(9),D(10),D(11)]
 cols=fmpq_mat([sqrows(S,B,u)[:8] for u in g]).transpose()
 A=fmpq_mat([row for row in cols.tolist()[:5]])
 assert red(A.det())
 V=-2*T(9)+210*D(9)+54*D(10)+10*D(11)+D(12)
 assert not any(sqrows(S,B,V)[:8])
 assert list(map(red,sqrows(S,B,V)[8:]))==[11,8,8]
 # Differentiating the actual division V = n*S + l*B + r.
 def change(ds,db,dv):
  N,G=divmod(V,S);L,E=divmod(G,B)
  DG=(dv-N*ds)%S
  DL,DE=divmod(DG-L*db,B)
  dc=db[7]/2
  val=[DG[15],DG[14],DG[13],DL[3]-B[7]*DL[4]/2-dc*L[4],DE[7],
       DE[6],DE[5],DE[3]-B[7]*DE[4]/2-dc*E[4]]
  v=fmpq_mat([[n]for n in val])
  v-=cols*A.inv()*fmpq_mat(v.tolist()[:5])
  assert not any(m[0]for m in v.tolist()[:5])
  return [red(m[0]) for m in v.tolist()[5:]]
 O=0*x
 assert change(S//Y/2,B//Y/4,fmpq(7,10)*T(10)+(V+2*T(9))//Y)==[0,0,0]
 assert change(O,O,6*T(13))==[3,11,9]
 assert change(O,O,12*D(13))==[7,6,10]
 def R(f):return 3*(f//x)+7*(f//x**2)
 assert change(R(S),R(B)/2,6*D(13)+2*D(14)+R(V-2*T(9)))==[1,2,6]
 print('rational cancellation exact; derivative responses at moving roots confirmed')
def triple():
 # Reconstruct column map without precomputing any residue or coefficient derivatives.
 y=nmod_poly([0,1],13)
 Y=y**2-1;S=Y**8;B=Y**4
 def col(f):
  G=f%S;L,E=divmod(G,B)
  return [int(v)for v in (G[15],G[13],L[3],E[7],L[1])]
 def m(i):return S*S//(y-1)**i-(-1)**i*(S*S//(y+1)**i)
 base=nmod_mat([col(f)for f in (m(9),m(10),y**13*Y**3,y**13,y*B)],13)
 Z=nmod_mat([col(y**i)for i in (25,23,21)],13)
 assert (Z*base.inv()).tolist()==[[1,8,8,8,2],[7,1,1,3,6],[3,0,7,5,2]]
 # The independent root functions use J=B^2-S in the degree 5,3 coordinates.
 def u(s,i):return (Y**8//(y-s)**i)%Y**4
 v=-sum(-2*u(s,5)+s*u(s,6)for s in (1,-1))
 assert v==y*Y**2
 print('triple root column map and odd fourth-root direction checked')
if __name__=='__main__':
 for a in (10,11,12):shifted(a)
 square(); triple()


