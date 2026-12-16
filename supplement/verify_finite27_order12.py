"""(12,15) at x^16(x-1)^16. The first scale on the left of order twelve."""
from verify_finite27_square import endpoint,chunk,x,a,b,I,o,nmod_mat,determinant
if not __debug__:raise RuntimeError("enable assertions")
from fractions import Fraction
def scalar(k,n):
 f=Fraction(1)
 for i in range(n):f=f*Fraction(1-k*i,k*(i+1))
 if k==2 and n in (9,10):f/=13
 return f.numerator*pow(f.denominator,-1,13)%13
def tier():
 # a=c, b=epsilon/t, x polynomial
 Y=x-1;B=x**4*Y**4;S=B**2
 s1=(S//Y)*b/2;b1=(B//Y)*b/4
 ids,F,j,G,L,E,last=endpoint(12,0,2)
 K=[0,10,0,3,3,2,8,0]
 src=[Y**26-1]+[S**2//Y**i for i in [9,13]]+[S**2//x**i for i in range(9,14)]
 V=sum(v*f for v,f in zip(K,src))
 def prod(X,Y,k):return sum((X[i]*Y[k-i]for i in range(max(0,k-len(Y)+1),min(k+1,len(X)))),o)
 def mov(V,V1):
  W,rem=divmod(V,S);f=chunk(rem)[::-1]
  u=chunk((V1-W*s1)%S)[::-1]
  A=chunk(B)[::-1][8:];D=chunk(b1)[::-1][8:]
  c=A[1]/2;d=D[1]/2
  l=[];m=[]
  for i in range(4):
   l.append(f[4+i]-prod(l,A,i))
   m.append(u[4+i]-prod(m,A,i)-prod(l,D,i))
  R=[f[i+8]-prod(l,A,i+4)for i in range(6)]
  T=[u[i+8]-prod(m,A,i+4)-prod(l,D,i+4)for i in range(6)]
  U=[T[i]-T[0]*A[i]-R[0]*D[i] for i in range(6)]
  return u[1:4]+[m[1]-c*m[0]-d*l[0],U[1]],[U[2],U[3],U[5]-c*U[4]-d*(R[4]-R[0]*A[4])]
 h10=10*scalar(2,10)*pow(scalar(2,9),-1,13)*b
 V1=h10*(S*S//Y**10)+scalar(2,13)*b**13*src[2]+12*a*src[7]+5*b*(src[1]//Y)
 V1+=b*sum(K[i]*(src[i]//Y)for i in range(3,7))
 T,g=mov(V,V1)
 ix=[0,1,3,4,5]
 M=nmod_mat([[int(r[i](0,0,0))for i in ix]for r in G],13)
 assert int(M.det())==7
 m=M.inv()
 for k,i in enumerate(ix):
  f=-sum(int(m[k,j])*T[j]for j in range(5))
  g=[u+f*v for u,v in zip(g,E[i])]
 P=[12*I,3*I,8*I]
 q=last([sum(v*g for v,g in zip(K,row))for row in zip(*L)])
 assert g==[7*a+3*b**13,6*a+11*b**13,10*a+9*b**13]
 assert q==[2,5,5]
 U=determinant([P,g,q])
 eq=b**5*scalar(4,5)-a
 assert eq==5*b**5-a and U==3*a+8*b**13
 assert eq.resultant(a*a-11,1).gcd(U.resultant(a*a-11,1))==1
 assert all(not sum(v*f for v,f in zip(K,row)) for row in G)
 assert all(not sum(v*f for v,f in zip(K,row)) for row in zip(*E))
 assert K[6]==8
 M0=nmod_mat([[int(z(0,0,0))for z in row]for row in G],13)
 R,rk=M0.rref()
 assert rk==5 and [[int(v)for v in row[5:]]for row in R.tolist()]==[[7,8,0],[2,8,0],[3,9,1],[1,1,0],[2,4,0]]
 print("next e column and determinant",g,U)
tier()

def directions():
 from flint import nmod_mpoly_ctx
 C=nmod_mpoly_ctx.get(('d','c','b'),13)
 d,c,b=C.gens()
 h=[1+0*d]
 for j in range(1,14):
  h.append((({2:b,3:c,4:d}.get(j,0*d))-sum(h[i]*h[j-i] for i in range(1,j)))/2)
 w=[1+0*d]
 for j in range(1,6):w.append((h[j]-sum(w[i]*w[j-i]for i in range(1,j)))/2)
 assert w[5]==-b*c
 assert h[9]==10*c*(b**3+8*b*d+10*c**2)
 h0=c*c-11
 y=[f.subs({'b':1})for f in h]
 assert y[9].gcd(y[11])==c
 rel=c*c+4*(1+8*d)
 assert y[11]//c-10*rel==d*(d+9)
 assert [f.subs({'d':4})%h0 for f in y[9:]]==[0,0,0,8,12*c]
 print("order 12 profile OK")
directions()

def even_tier():
 from verify_finite27_square import cf
 # Two separate differentials. Keep only terms through t^2.
 Y=x-1;B=x**4*Y**4;S=B**2
 ids,F,j,G,L,E,last=endpoint(12,0,2)
 K=[0,11,0,2,2,10,1,0]
 src=[Y**26-1]+[S**2//Y**i for i in [9,13]]+[S**2//x**i for i in range(9,14)]
 V=sum(v*f for v,f in zip(K,src))
 ix=[0,1,3,4,5]
 M=nmod_mat([[int(r[i](0,0,0))for i in ix]for r in G],13)
 m=M.inv()
 def response(s1,b1,U):
  # First-order remainder and long division, now using row polynomials.
  Q,R=divmod(V,S)
  r=(U-Q*s1)%S
  def divide(V):
   q,r=divmod(V,B)
   return q-cf(q,0),r
  rhi=[cf(r,i)for i in (15,14,13)]
  r-=sum(v*x**i for v,i in zip(rhi,(15,14,13)))
  A,R0=divide(R)
  q=V%S//B
  p,r0=divide(r-q*b1)
  c=cf(B,7)/2
  T=rhi+[cf(p,3)-c*cf(p,4)-cf(b1,7)/2*cf(A,4),cf(r0,7)]
  e=[cf(r0,6),cf(r0,5),cf(r0,3)-c*cf(r0,4)-cf(b1,7)/2*cf(R0,4)]
  for k,i in enumerate(ix):
   f=-sum(int(m[k,j])*T[j]for j in range(5))
   e=[u+f*v for u,v in zip(e,E[i])]
  return e
 U=(K[1]*(scalar(2,10)*pow(scalar(2,9),-1,13)+7))*(src[1]//Y)
 U+=sum(K[i]*(src[i]//Y)for i in range(3,7))
 assert not any(response((S//Y)/2,(B//Y)/4,U))
 V1=6*src[7]+2*(S*S//x**14)
 V1+=2*K[1]*(3*(src[1]//x)+7*(src[1]//x**2))
 V1+=sum(K[i]*(3*(src[i]//x)+7*(src[i]//x**2)) for i in range(3,7))
 e=response(3*(S//x)+7*(S//x**2),8*(B//x)+10*(B//x**2),V1)
 q=last([sum(v*g for v,g in zip(K,row))for row in zip(*L)])
 assert e==[1,2,6] and q==[11,8,8]
 def low(f):
  V=chunk(f%B);return [V[7],V[6],V[5],V[3]-cf(B,7)*V[4]/2]
 j=[11*g+10*h+3*i for g,h,i in zip(low(S//x**5),low(S//x**6),low(S//Y**5))]
 assert j==[0,0,3,4]
 assert [v-w for v,w in zip(low(S//x**5),low(S//Y**5))]==[0,12,3,8]
 assert nmod_mat([[0,3,4],[1,2,6]],13).rank()==2
 assert nmod_mat([[11,8,8],[1,2,6]],13).rank()==2
 print("separate last gate columns",j,e,q)

def even_forms():
 from flint import nmod_mpoly_ctx
 T=nmod_mpoly_ctx.get(('a','b','c','d'),13)
 a,b,c,d=T.gens();o=0*b;I=o+1
 def rt(W,n):
  s=[I]
  for i in range(1,n+1):s.append(((W[i] if i<len(W)else o)-sum(s[k]*s[i-k]for k in range(1,i)))/2)
  return s
 L=[I,a,b,c,d]
 h=rt(L,14);D=rt(h,8)
 assert h[10].subs({'a':0,'c':0})==8*b*(b*b+2*d)*(b*b+9*d)
 assert not h[12](0,1,0,10)
 for i,j in ((1,6),(0,1)):
  M=nmod_mat([[int(f.derivative(k)(0,i,0,j))for k in [0,2]]for f in [h[9],h[11]]],13)
  r=M.inv()*nmod_mat(2,1,[0,10*int(h[12](0,i,0,j))],13)
  def mov(f):return sum(int(f.derivative(k)(0,i,0,j))*int(r[m,0])for m,k in enumerate([0,2]))%13
  if i==1:
   assert [int(h[n](0,i,0,j))for n in (12,14)]==[1,2]
   assert [int(x)for x in r.entries()]==[6,7]
   assert [mov(h[1]),int(h[2](0,i,0,j)),mov(h[13]),mov(D[5]),int(D[6](0,i,0,j))]==[3,7,6,11,10]
  else:
   assert not int(D[6](0,i,0,j)) and not mov(D[5])
   assert int(h[10].derivative(1)(0,i,0,j))
 print("both even profiles checked")
even_forms()
even_tier()

def rational_audit():
 from flint import fmpq_poly as poly,fmpq_mat as mat,fmpq as F
 X=poly([0,1]);Y=X-1;B=X**4*Y**4;S=B**2
 P0=poly([0]+[F(26, i)*(X**11*Y**14)[i-1]for i in range(1,27)])
 src=[P0,S**2//Y**9]+[S**2//X**i for i in range(9,13)]
 def proj(p):
  r=p%S;L,E=divmod(r,B)
  return [r[15],r[14],r[13],L[3]+2*L[4],E[7],E[6],E[5],E[3]+2*E[4]]
 V=mat([proj(p)[:5]for p in src[:-1]]).transpose()
 a=V.solve(mat([proj(-src[-1])[:5]]).transpose())
 K=list(a.entries())+[F(1)]
 R=proj(sum(f*p for f,p in zip(K,src)))
 assert K==[0,-2,210,54,10,1] and not any(R)
 def response(U,s1=poly(),b1=poly()):
  P=sum(f*p for f,p in zip(K,src));W,R=divmod(P,S)
  A,E=divmod(R,B)
  r=(U-W*s1)%S
  L,F1=divmod(r-A*b1,B)
  y=[r[15],r[14],r[13],L[3]+2*L[4]-b1[7]*A[4]/2,F1[7]]
  c=V.solve(-mat([y]).transpose())
  r+=sum(f*(p%S)for f,p in zip(c.entries(),src))
  assert not any(r[i] for i in (15,14,13))
  L,F1=divmod(r-A*b1,B)
  assert not F1[7] and L[3]+2*L[4]==b1[7]*A[4]/2
  def red(v):return int(v.numerator)*pow(int(v.denominator),-1,13)%13
  return list(map(red,[F1[6],F1[5],F1[3]+2*F1[4]-b1[7]*E[4]/2]))
 D=[S*S//X**i for i in range(15)]
 T=sum(K[i]*src[i] for i in range(2,6))
 # right tilt acts with half on local right tails and with one on left tails
 U=K[1]*(F(1,2)+F(-17,20))*(src[1]//Y)+T//Y
 assert response(U,(S//Y)/2,(B//Y)/4)==[0]*3
 assert response(6*D[13]+2*D[14]+3*((2*K[1]*src[1]+T)//X)+7*((2*K[1]*src[1]+T)//X**2),
    3*(S//X)+7*(S//X**2),F(3,2)*(B//X)+F(7,2)*(B//X**2))==[1,2,6]
 assert response(12*D[13])==[7,6,10]
 assert response(6*(S*S//Y**13))==[3,11,9]
 print('rational baseline and four first variations OK')
rational_audit()

