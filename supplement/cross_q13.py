"""Check the finite non-even quadratic-times-square obstruction for 13,13."""
from frob_square import *
if not __debug__:raise RuntimeError("enable assertions")

def regular():
    T=nmod_mpoly_ctx.get(('d','t','z'),13);d,t,z=T.gens();o=0*d;I=o+1
    F,j,E,S,M,proj,last=quad_obst(I,d+t,t,I,'direct')
    assert F==11*d**4+6*d**3+4*d*d*t+10*d*d+12*d*t+10*t*t+6*t
    e1,e2=parallel(E,j)
    assert e1.resultant(F,1).gcd(e2.resultant(F,1))==(d+3)**4
    assert F.subs({'d':-3})==10*t*(t-2)
    assert e1(-3,2,0)!=0
    K=[o if not k or k%2 else comb(13,k//2)//13*(z**(13-k//2)-t**(13-k//2)) for k in range(25)]
    P=[[o]*26+[I],[o]*27+[I],[o]*13+[I],[o]*13+M,product_poly(K,M)]
    N,L,_=zip(*(proj(p)for p in P))
    N,L=map(list,(N,L))
    for V in (N,L):
     assert all(not f%(z-t)**8 for f in V[-1])
     V[-1]=[f//(z-t)**8 for f in V[-1]]
    A=[list(v) for v in zip(*N)]
    h=determinant(A)
    R=t*t*(t+d*d)**6
    assert not h%R
    h=(h//R)
    print('h',h.degrees(),len(h))
    def disc(f):return f.resultant(F,1)
    def red(f):return f.compose(t,d,z) % F.compose(t,d,z)
    def rdt(f):return red(f).compose(t,d,z)
    
    from cross_smooth13 import poly_gcd as pg
    def gz(A,B,f):
     return pg(A.compose(d,z,t),B.compose(d,z,t),f).compose(d,z,t)
    V=[]
    for lm in quad_lambda(A):
     Y=last([sum(u*v[k]for u,v in zip(lm,L))for k in range(4)])
     V.extend(parallel(E,Y))
    H=rdt(h)
    X=0*d
    for f in V:
     D=rdt(H.resultant(rdt(f),2))
     X=X.gcd(disc(D))
    assert X==(d+10)**2*(d+3)**16*(d+7)**16*(d*d+5*d+1)**48*d**153
    print('elimination',X.factor())
    roots=[0,-2,6,-6,1]
    assert not any(sum(int(row[i](3,-2,-1))*roots[i]for i in range(5))%13 for row in A)
    assert any(int(f(3,-2,-1))for col in quad_lambda(A)for f in col)
    for x,ts in [(d+10,[-2,2]),(d+3,[2]),(d+7,[-4]),(d,[2]),(d*d+5*d+1,[d*d-(4*d*d+12*d+6)/10])]:
     assert len(x.factor()[1])==1
     if len(ts)==2:tsall=ts
     elif x==d*d+5*d+1:tsall=ts+[-d*d]
     else:tsall=ts+[0]
     assert not (F-10*(t-tsall[0])*(t-tsall[1]))%x
     for i in ts:
      w=(I*i)%x
      def sub(f):return f.compose(d,w,z)%x
      assert not sub(F)
      assert sub(t*(t+d*d))
      T0=sub(h)
      for f in V:T0=gz(T0,sub(f),x)
      if x==d+10 and w==-2*I:
       assert T0==5*(z+1)
      else:assert T0 and T0.degrees()[2]==0
      print(x,w,'remaining',T0)

def collision():
    from cross_smooth13 import poly_gcd
    T=nmod_mpoly_ctx.get(('a','z','l'),13);a,z,l=T.gens();o=0*a;I=o+1
    p=a*a+2*a+7;b=a;t=3*a+11;s=t-b
    assert p.factor()[1]==[(p,1)]
    F,j,E,S,M,proj,last=quad_obst(I,b,t,I,'direct')
    def polar(k):
     P=product_poly(S,S)
     for _ in range(k):
      Q=[o]*(len(P)-1)
      for i in range(len(Q)-1,-1,-1):Q[i]=(P[i+1]+(Q[i+1]*s if i+1<len(Q)else o))%p
      P=Q
     return P
    K=[o if not k or k%2 else comb(13,k//2)//13*(z**(13-k//2)-t**(13-k//2)) for k in range(25)]
    P=[[o]*26+[I],[o]*13+[I],[o]*13+M,product_poly(K,M),polar(9),polar(10)]
    N,L,_=zip(*(proj(q)for q in P))
    A=[[f%p for f in row]for row in zip(*N)]
    v=[(-1)**k*determinant([r[:k]+r[k+1:]for r in A])%p for k in range(6)]
    G=last([sum(u*w[i]for u,w in zip(v,L))%p for i in range(4)])
    assert parallel(E,j)[0]%p==12*I
    f,g=parallel(E,G)
    D=poly_gcd(f%p,g%p,p)
    assert D.degrees()[1]==16
    while D.degrees()[1]>0:
     d=D.degrees()[1]
     from cross_smooth13 import coeffZ
     q=(z**d*coeffZ(D,d))
     if D.compose(a,t,l)%p:break
     h=0*a;V=D
     for i in range(d,0,-1):
      w=coeffZ(V,i)*z**(i-1)
      h+=w
      V=(V-w*(z-t))%p
     D=h%p
    assert D==10*a+7
    print('collision: gcd is a unit away from z=t')

def variation():
    T=nmod_mpoly_ctx.get(('b','t','u','z','p','q','g','h'),13)
    b,t,u,z,p,q,g,h=T.gens();o=0*b;I=o+1
    K=[o if k%2 or not k else comb(13,k//2)//13*(z**(13-k//2)-t**(13-k//2)) for k in range(26)]
    for i in range(13):K[2*i+1]-=u*comb(12,i)*t**(12-i)
    for i in range(12):K[2*i+2]-=6*u*u*comb(11,i)*t**(11-i)
    F,j,E,S,M,proj,last=quad_obst(I,b,t,I,'direct',shift=u)
    H=product_poly(K,M)
    for i in range(7):H[i+13]+=h*M[i]
    H[13]+=g;H[26]+=p;H[27]+=q
    A,L,_=proj(H)
    Y=[F]+A+parallel(E,last(L))
    a0=(1,-2,0,-1,0,-2,6,-6)
    assert not any(int(f(*a0)) for f in Y)
    assert [int(f(*a0))for f in L]==[0,0,7,9]
    from flint import nmod_mat
    J=nmod_mat([[int(f.derivative(i)(*a0))for i in range(8)]for f in Y],13)
    v=(3,11,11,3,10,0,11,1)
    assert J.rank()==7 and not any(int(y) for y in (J*nmod_mat(8,1,v,13)).entries())
    assert all(J[4,i]==J[6,i]for i in range(8))
    s=(Y[6]-Y[4]).compose(*(x+y*b for x,y in zip(a0,v)))
    assert s%(b**3)==4*b**2
    print('exception: rank 7, quadratic obstruction',s%(b**3))

if __name__=="__main__":
    regular()
    collision()
    variation()
