"""AP equal branch: independent Laurent tails over Q and F13 with explicit norms.
Does not call lastgate.py, verify_ap169_equal.py, AP scripts or flint resultants.
"""
from flint import ctx,fmpq,fmpq_mpoly_ctx,nmod_mpoly_ctx
from math import comb
from itertools import permutations
from functools import reduce
import os,ctypes
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError('leave assertions enabled')
def init(P,W):
 global One,O,weightlist,M
 M=P
 One=M.gens()[0]**0; O=One*0;weightlist=W
def wt(m):return sum(j*k for j,k in zip(m,weightlist))
def cut(p,n):return M.from_dict({a:v for a,v in p.to_dict().items()if wt(a)<=n})
def grade(p,n):return M.from_dict({a:v for a,v in p.to_dict().items()if wt(a)==n})
def scalar(p):return p.to_dict().get((0,)*len(weightlist),0)
def jacobian():
 # y is ordinary polynomial variable, not the generating variable at infinity.
 R=fmpq_mpoly_ctx.get(('y',))
 y,=R.gens()
 S=y**16+y**12/2-y**8/8+y**4/16-5*(y**0)/128
 B=y**8+y**4/4-3*(y**0)/32
 def col(k):
  dp=y**(32-k)
  if k==13:dp+=y**15
  ds=dp//S/2;db=ds//B/2
  dG=2*S*ds-dp; dJ=2*B*db-ds
  return [dJ[(7,)]]+[dG[(i,)]for i in (15,14,13,11)]
 from flint import fmpq_mat
 J=fmpq_mat([col(k)for k in (2,3,5,9,13)]).transpose()
 assert J.det()==fmpq(-1225,2097152)
 # Inverse applied to -2 times b9,s17,s18,s19,s21+s17/2.
 A=fmpq_mat([[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,fmpq(1,2),0,0,1]])
 V=fmpq_mat([[0,0,fmpq(-256,35),0,0],[0,0,0,fmpq(-256,35),0],
             [-28,-16,0,0,-64],[-25,-12,0,0,-48],[fmpq(5,4),-5,0,0,-4]])
 assert J*V==2*A
 print('raw Laurent pivots determinant',J.det())
def truncate_roots(p,n,m):
 # Binomial powers of 1+u. u starts at descending index 2.
 s=[One]+[O]*m;b=s[:]
 aj,bj=One,One
 q=s[:]
 for k in range(1,m//2+1):
  q=[cut(sum((q[i-j]*p[j]for j in range(2,i-2*k+3)),O),n)for i in range(m+1)]
  aj=aj*(3-2*k)/(2*k)
  bj=bj*(5-4*k)/(4*k)
  for i in range(2*k,m+1):
   if q[i]:s[i]+=aj*q[i]
   if i<=9 and q[i]:b[i]+=bj*q[i]
 return s,b
def full(p,H):
 r=p[:]
 for j in (0,2,3,4,5,6):r[13+j]+=H*p[j]
 return r
def conv(p,k,n):return cut(sum((p[i]*p[k-i]for i in range(max(0,k-len(p)+1),min(k+1,len(p)))),O),n)
def solve(p,n):
 p=p[:];u9=p[9];p[9]=O;H=O
 for k in [2,3,5,6,7,9,10,11,13]:
  if k>n:break
  s,b=truncate_roots(full(p,H),k,21)
  if k%4==2:p[2]-=256*grade(s[18],k)/35
  if k%4==3:p[3]-=256*grade(s[19],k)/35
  if k%4==1:
   a,r,z=[grade(v,k)for v in (b[9],s[17],s[21])]
   p[5]-=28*a+16*r+64*z
   p[9]-=25*a+12*r+48*z
   H+=5*a/4-5*r-4*z
 r=full(p,H);s,b=truncate_roots(r,n,21)
 assert not any([b[9],s[17],s[18],s[19],s[21]])
 s=s[:17];b=b[:9]
 G={k:conv(s,k,n)-cut(r[k],n)for k in range(17,30)}
 assert not any(G[k]for k in (17,18,19,21))
 # Long division by B to remainder degree <= 7.
 l=[O]*5
 for k in range(20,25):
  a=G[k];l[k-20]=a
  for j in range(k,min(k+9,30)):G[j]-=cut(a*b[j-k],n)
 F=G[25] # b7=0
 L=l[:4];Q0=conv(L,0,n)
 rows=[]
 for i in (2,3,5):
  rows.append((conv(b,8+i,n)-s[8+i],G[24+i],conv(L,i,n)-cut(b[i]*Q0,n)))
 return cut(p[9]-u9,n),H,F,rows
def evalw(col,w):return 4*w*w*col[0]-4*w*col[1]+col[2]
def diffw(col,w):return 8*w*col[0]-4*col[1]
def generic():
 names=('C','U7','U8','U9','U10','U11','U12','U13','V')
 T=fmpq_mpoly_ctx.get(names)
 for m in (3,7):
  init(T,list(range(2,10))+[m])
  c,d,_,u9,*etc,v=T.gens()
  p=[O]*30;p[0]=p[4]=One
  p[6:14]=T.gens()[:8];p[19]=v
  W,H,F,(a,b,r)=solve(p,9)
  assert grade(W,5).subs({'V':0})==6*c*d/7-u9
  assert not any(cut(f,5) for f in a)
  assert not any(cut(f,6)-grade(f,3)for f in b)
  assert not any(cut(f,8)-grade(f,5)for f in r)
  if m==3:
   assert cut(F,8)==3*c*v/28
   assert not cut(H-8*F,8)
   assert not grade(H-8*F,9).subs({'V':0})
   def lead(f,n,t0):
    q,h=divmod(grade(f,n),t0)
    assert not h and q.is_constant()
    u=scalar(q)
    return int(u.p)*pow(int(u.q),-1,13)%13
   assert [lead(f,3,v)for f in b]==[9,11,12]
   assert [lead(f,5,c*v)for f in r]==[3,6,8]
   # Check rational CJ coefficient before discarding terms.
   print('CJ exact residual in Q3(10)-6F/8',grade(evalw(r,10)-6*F/8,5))
   assert not lead(evalw(r,10)-6*F/8,5,c*v)
  else:
   assert not cut(F,8) and not (H-8*F)
   for k,alpha in [(5,1),(-7,7)]:
    w=fmpq(k,64)
    assert not cut(evalw(a,w),9)
    assert cut(evalw(b,w),7)==(-v/64 if k==5 else 7*v/32)
    assert not cut(evalw(r,w)+2*c*evalw(b,w)/7+alpha*F/32,9)
    print('Q exact root',w,'T9=0 Q6 through 9 zero; Q5 weight 7',grade(evalw(b,w),7))
if __name__=='__main__':
 jacobian();generic()
def split(p,k):
 return {i:M.from_dict({m[:k]+(0,)+m[k+1:]:r for m,r in p.to_dict().items() if m[k]==i})for i in range(p.degrees()[k]+1)}
def norm(P,Q,k):
 # Norm of Q in R[d]/(P) where P is quadratic with constant leading coefficient.
 p=split(P,k)
 assert len(p)==3 and p[2].is_constant()and p[2]

 x=M.gens()[k]
 a,b=p[1]/p[2],p[0]/p[2];q=split(Q,k)
 u,v=O,O
 for i in range(len(q)-1,-1,-1):
  u,v=q[i]-v*b,u-v*a
 assert not (Q-u-v*x)%P
 return u*u-a*u*v+b*v*v
def linres(P,Q,k):
 p=split(P,k);q=split(Q,k)
 assert len(p)==2 and p[1]
 # Evaluate at -p0/p1 while multiplying back to a polynomial. No assumption p1 is a unit.
 n=len(q)-1
 return sum((s*(-p[0])**i*p[1]**(n-i)for i,s in q.items()),O)
def sylvester(a,b):
 p=[4*a[0],-4*a[1],a[2]];q=[4*b[0],-4*b[1],b[2]]
 H=[p+[O],[O]+p,q+[O],[O]+q]
 return sum(((-1)**sum(i>j for i,j in permutations0)*reduce(lambda x,y:x*y,[r[i]for r,i in zip(H,V)],One)for V in permutations(range(4))for permutations0 in [[(V[j],V[k])for j in range(4)for k in range(j+1,4)]]),O)
def rational_u(k,x):
 # Direct translated integral. k=19 is checked separately in Q[x].
 return sum((25*comb(12,i)*(-1)**i*comb(25-2*i,32-k)*(-x)**(k-7-2*i)/(25-2*i)
             for i in range((k-7)//2+1)),O)
def Dtails():
 T=fmpq_mpoly_ctx.get(('x',))
 init(T,[0]);x,=T.gens()
 def A(k):return sum((comb(13,i)*(-1)**i*comb(26-2*i,k-2*i)*(-x)**(k-2*i)for i in range(k//2+1)),O)
 def red(q):return [int(q[(i,)].p)*pow(int(q[(i,)].q),-1,13)%13 for i in range(q.degrees()[0]+1)]


 b=[One]
 for j in range(1,7):b.append(-sum(A(j-i)*b[i]for i in range(j)))
 assert b[1]==26*x and b[2]==351*x*x+13
 for k in range(7,30):
  for i in range(7):
   y=sum((b[j]*A(k-i-j)for j in range(7-i)if k-i-j<=26),O)
   if k==13+i:y+=2*x**13
   if k==26+i:y-=x**26-1
   assert not any(red(y))
  y=13*rational_u(k,x)/25-(1 if k==19 else 0)
  assert not any(red(y))
 assert red(13*rational_u(19,x)/25)==[1]+[0]*12
 D={k:red(rational_u(k,x))for k in range(7,18)}
 assert D[17]==[6,0,5,0,4,0,3,0,2,0,1]
 print('D17 ascending',D[17],'H19 minus 1, mod 13 = zero')
 return D
def branch(m,tail):
 T=nmod_mpoly_ctx.get(('d','v','x','t'),13)
 init(T,[0,0,0,1])
 d,v,x,t=T.gens()
 c=-(x*x+9) if m==7 else x*0
 p=[O]*30;p[0]=p[4]=One;p[6]=c*t*t;p[19]=v*t**m
 for k,co in tail.items():
  p[k]=d*sum(h*x**i for i,h in enumerate(co))*t**(k-4)
 assert p[9]==d*(x*x+9)*t**5
 W,H,F,(a,b,r)=solve(p,9 if m==3 else 13)
 def layer(f,k):return grade(f,k).subs({'t':1})
 if m==3:
  assert not layer(W,5)%(x*x-4)
  assert not cut(H-8*F,8)
  fix=lambda q:q.subs({'x':2})
  A=fix(layer(evalw(a,10),6))
  B=fix(layer(evalw(r,10)-6*F/8,9))
  C,rem=divmod(fix(layer(H-8*F,9)),v)
  assert not rem
  assert A==2*d**2+11*d*v+d+10*v**2
  assert B==8*d**3+5*d*d+8*d*v**2+4*d*v+8*d+5*v**3
  assert C==11*d*d+7*d*v+3*d+6*v*v
  p,q=norm(A,B,0),norm(A,C,0)
  print('m=3lambda norms',p.factor(),q.factor())
  assert p.gcd(q)==v*v
  assert A.subs({'v':0})==2*d*(d-6) and C.subs({'v':0,'d':6})==11
  print('3lambda<m<7lambda: d=6, C=11')
  return
 assert not layer(W,5)
 assert not cut(H-8*F,12)
 DD=layer(H-8*F,13)+2*x**13
 E=layer(F,9)
 print('D =',DD)
 assert E==7*x*x*d+5*x*x*v+5*x*d*d+9*d**3+3*d+6*v
 assert [layer(f,6)for f in a]==[d*(d-3*x)*i for i in (12,11,10)]
 fix=lambda q:q.compose(3*x,v,x,t)
 A=[fix(layer(f,7))for f in b]
 B=[fix(layer(f,9))for f in r]
 assert A==[9*x+9*v,5*x+11*v,x+12*v]
 assert B==[10*x*x*v+5*x+12*v,4*x**3+7*x*x*v+11*x+11*v,5*x**3+5*x*x*v+6*v]
 R=sylvester(A,B)
 r1,r2=linres(fix(E),fix(DD),1),linres(fix(E),R,1)
 print('singular: clearing v',r1.factor(),r2.factor(),'gcd',r1.gcd(r2))
 assert r1.gcd(r2)==x
 nov=lambda q:q.subs({'v':0})
 Y,h=divmod(nov(E),d);assert not h
 h=norm(Y,nov(DD),0)
 print('regular first norm',h.factor())
 for n,alpha in [(5,1),(-7,7)]:
  w=n*pow(64,-1,13)%13
  assert not cut(evalw(a,w),9)
  assert layer(evalw(b,w),7)==((-v/64) if n==5 else 7*v/32)
  comb0=evalw(r,w)+2*c*t*t*evalw(b,w)/7+alpha*F/32
  comb1=diffw(r,w)+2*c*t*t*diffw(b,w)/7
  assert not cut(comb0,12)
  U=nov(layer(comb0,13)*layer(diffw(a,w),6)-layer(evalw(a,w),10)*layer(comb1,9))
  g=norm(Y,U,0)
  print('regular root',w,'U =',U)
  print('norm',g.factor(),'gcd',h.gcd(g))
  assert h.gcd(g)==1
if __name__=='__main__':
 tail=Dtails()
 branch(3,tail)
 branch(7,tail)


def single_sources():
 T=fmpq_mpoly_ctx.get(('z',))
 for k,wgt in ((13,9),(17,13),(19,7)):
  init(T,[wgt]);z,=T.gens();p=[O]*30
  p[0]=p[4]=One;p[k]=z
  W,H,F,(a,b,r)=solve(p,13)
  if k==13:assert (W,H,F)==(-6*z,z/2,z/16)
  if k==17:assert (W,H,F)==(6*z,-3*z/2,-z/16)
  if k==19:assert b==(6*z/5,11*z/40,21*z/512)
  for j,alpha in ((5,1),(-7,7)):
   w=fmpq(j,64)
   assert not evalw(r,w)+alpha*F/32
  print('isolated input',k,'W,H,F,H-8F:',W,H,F,H-8*F)
if __name__=='__main__':single_sources()
