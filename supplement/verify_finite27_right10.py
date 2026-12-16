"""Final square profile in (10,17), with a direct square-root audit."""
if not __debug__: raise RuntimeError("enable assertions")
from verify_finite27_square import endpoint,kernel6,x,a,b,I,chunk,cf
from flint import nmod_mat
Y=x-1;B=x**3*Y**5;S=B**2
def low(f):
 V=chunk(f%B);return [V[7],V[6],V[5],V[3]-cf(B,7)*V[4]/2]
def root(W,n):
 A=[I]
 for i in range(1,n+1):
  A.append(((W[i] if i<len(W)else 0*I)-sum(A[k]*A[i-k]for k in range(1,i)))/2)
 return A
def left():
 _,F,j,G,L,E,last=endpoint(10,1,1)
 z,l,e,q=kernel6(G,L,E,last)
 assert z==[0,6,6,12,2,12] and not any(e) and q==[1,9,11]
 h=root([I,a,b],8);D=root(h,6)
 f=h[7]//(a*a-4*b)
 assert f*(a*a-4*b)==h[7] and f==a*(a**4+7*a*a*b+4*b*b)
 assert h[8]==7*b*(a*a-4*b)*(a**4+6*a*a*b+2*b*b)
 assert D[4]==2*(a**4+11*a*a*b+3*b*b)
 for g in [h[8],D[4]]:
  assert g(0,0,1) and g.subs({'a':1}).gcd(f.subs({'a':1}))==1
 assert low(S//x**4)==[12,5,3,7]
 assert low(S//Y**6)==[1,9,6,4]
 print("left tail and two parallel columns OK")
def right():
 h=root([I,a+2*b,2*a*b+b*b,a*b*b],16)
 D=root(h,6)
 assert D[6]==2*(a+3*b)*(a-b)**5
 assert h[13]==6*a**13
 assert root(root([I,2*a,a*a],6),6)[6]==7*a**6
 for v in [1,4]:
  K=sum(h[13+i]*D[3-i]for i in range(4))
  assert K(0,1,v)==6*cf((1+x)**4*(1+v*x)**8,3)
  assert int(K(0,1,v))==(6*(12 if v==1 else 8))%13
 assert low(Y**26-1)==[11,5,4,0]
 assert low(B//Y)==[1,9,6,4]
 assert nmod_mat([[1,9,11],[3,10,5]],13).rank()==2
 print("right residue and direction OK")
def audit():
 # Work in F_13[t][X], without local series in 1/Y or the tail formula.
 from flint import nmod_poly as P
 zero=P([],13);t=P([0,1],13);one=t**0
 def mul(A,D):
  C=[zero]*(len(A)+len(D)-1)
  for i,u in enumerate(A):
   for j,v in enumerate(D):C[i+j]=C[i+j]+u*v
  return C
 def power(A,n):
  f=[one]
  for i in range(n):f=mul(f,A)
  return f
 def sqrt(A):
  n=(len(A)-1)//2;W=[one]
  for i in range(1,n+1):
   W.append((A[-1-i]-sum((W[j]*W[i-j]for j in range(1,i)),zero))*7)
  return W[::-1]
 for v in [1,4]:
  f=mul([zero]*12+[one],power([-one,one],17))
  f=mul(f,mul([t-1,one],power([v*t-1,one],2)))
  s=sqrt(f);p=sqrt(s)
  r=[(c-d)*7 for c,d in zip(f,mul(s,s))]
  for k in range(32,7,-1):
   for i in range(9):r[k-8+i]=r[k-8+i]-r[k]*p[i]
  assert all(all(not u[i]for i in range(16)) for u in r[:8])
  g=sum(int(u[16])*x**j for j,u in enumerate(r[:8]))
  assert g==6*(12 if v==1 else 8)*(B//Y)
  print("direct division v =",v,"coefficient t^16",g)
if __name__=="__main__":left();right();audit()
