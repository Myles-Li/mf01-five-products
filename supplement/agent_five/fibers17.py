"""Small exact tests for FIBERS17.md. Finite Z chart after centering."""

from pole17 import *
R=nmod_mpoly_ctx.get(('u','v','w','a','b','c'),17)
u,v,w,a,b,c=R.gens()
O=u*0
H,S,j,e,q=high(build(u,O+1,v,w,a,b,c))
Y=build(u,O+1,v,w,a,b,c);Y[15]+=O+1
H_1,*_=high(Y)
D=[q-p for p,q in zip(H,H_1)]

def baseline():
 # No escape in the tau direction over finite base.
 f,g,h=[p.subs({'v':0,'w':0,'a':0,'c':0})for p in (H[0],H[1],D[5])]
 assert gcd([g.resultant(f,4),h.resultant(f,4),g.resultant(h,4)])==1
 # At infinity where z=u=v=0 normalize w=1.
 Q=build(O,O,O,O+1,a,b,c)
 F=high(Q)[0];Q[15]+=1
 T=[j-i for i,j in zip(F,high(Q)[0])]
 assert T[2]==1 and F[0]==10*a*b+10*c+2
 C=c-F[0]/10
 P=[(F[i]-T[i]*F[2]).compose(u,v,w,a,b,C) for i in (1,3,4,5)]
 assert gcd([P[0].resultant(f,4)for f in P[1:]])==a
 assert P[0].subs({'a':0})==5*b and P[2].subs({'a':0,'b':0})!=0
 print("Unbounded tau and w=1 PASS")

def certificate_bounds():
 assert H[0].derivative(4).derivative(3)==10
 assert H[0].derivative(5).derivative(2)==10
 assert H[1].derivative(5).derivative(5).derivative(5)==0
 A=H[1].derivative(5).derivative(5)/2
 assert A.derivative(4)==14 and A.derivative(3)==3*u+12
 assert H[2].derivative(5).derivative(5).derivative(5)==-6
 w0=w-H[0].derivative(5)/10
 a0=a-H[0].derivative(4)/10
 f=H[0].compose(u,v,w0,a0,b,c)
 assert f.subs({'u':-4,'v':0})==13
 assert D[:5]==[O,v,w,a,c] and D[5].derivative(4).derivative(4)==-2
 for h,n,r in zip(H,[9,17,18,19,21,25],[1,3,3,3,4,5]):
  assert all(sum(i*j for i,j in zip((1,2,3,4,5,6),k))<=n and sum(k[4:])<=r for k in h.to_dict())
 print("Degree and coprimality inputs PASS")

def b_limit():
 def cb(h,j):
  return R.from_dict({(x,y,z,k,0,p):r for (x,y,z,k,l,p),r in h.to_dict().items() if l==j})
 G=[cb(H[0],1)]+[cb(H[i],3)+D[i]for i in (1,2,3,4)]
 
 V=v-G[1]/6
 W=w-G[2].compose(u,V,w,a,b,c)/6
 A=a-G[3].compose(u,V,W,a,b,c)/6
 M=[h.compose(u,V,W,A,b,c)for h in G]
 
 C=c-M[4]/6
 g=u**4+16*u**3+2*u+3
 R0=(V*cb(H[2],2)-W*cb(H[1],2)).compose(u,V,W,A,b,C)
 assert M[0]==8*g and M[1:4]==[O]*3
 assert [V,W,A,C]==[3*u**2+7*u+1,u**3+12*u**2+5*u+1,5*u**4+12*u**3+15*u**2+12*u+11,3*u**6+4*u**5+7*u**4+13*u**3+2*u**2+6*u+10]
 assert R0%g==15*u**3+4*u**2+8*u+1 and R0.gcd(g)==1
 assert cb(H[4],3).derivative(5)==5
 assert cb(H[1],3)==16*u*u+9*u+5*v+11
 assert cb(H[4],4)==0 and cb(H[5],5)==1 and cb(D[5],2)==-1
 T1=(cb(H[5],4)+cb(D[5],1)).compose(u,V,W,A,b,C)
 F17=cb(H[1],2).compose(u,V,W,A,b,C)+V*T1
 assert F17%g==9*u**3+14*u*u+14*u+14 and F17.gcd(g)==1
 print("b-pole, fixed u and v PASS")
 

def b_jacobian():
 R=nmod_mpoly_ctx.get(('u','z','v','w','a','c','t'),17)
 u,z,v,w,a,c,t=R.gens();O=u*0
 P=build(u,z,v,w,a,O+1,c);P[15]+=1+t
 H=high(P)[0]
 for i,h in enumerate(H):
  M=[int(h[(0,)*j+(1,)+(0,)*(6-j)])for j in range(7)]
  assert M==[[0,0,0,0,10,0,0],[0,0,6,0,0,0,0],[0,0,0,6,0,0,0],
             [0,0,0,0,6,0,0],[0,0,0,0,0,6,0],[0,0,0,0,0,0,16]][i]

def a_limit():
 d0=[1,3,4,4,4,5]
 def at(f,k):
  return R.from_dict({(x,y,z,0,l,p):v for (x,y,z,h,l,p),v in f.to_dict().items()if h+p==k})
 def subres(F,i):
  return at(H[i],d0[i]-F),at(D[i],d0[i]-3-F)
 G=[subres(0,i)for i in range(6)]
 def ev(f,Y,T):
  return f[0].compose(*Y)+T*f[1].compose(*Y)
 C0=5*v
 Y=[u,v,w,O,b,C0]
 B0=b-ev(G[0],Y,O)/10
 T0=-ev(G[3],Y,O)
 Y[4]=B0
 Q=[ev(q,Y,T0)for q in G]
 assert not any(Q[i] for i in (0,2,3)) and Q[4]==9*Q[5]
 G1=[subres(1,i)for i in range(6)]
 def diff(i,xi):
  return ev([q.derivative(xi) for q in G[i]],Y,T0)
 V=[ev(p,Y,T0)for p in G1]
 C1=-V[2]/5
 B1=-(V[0]+C1*diff(0,5))/10
 T1=-(V[3]+C1*diff(3,5))
 R1=[V[i]+diff(i,4)*B1+diff(i,5)*C1+G[i][1].compose(*Y)*T1 for i in range(6)]
 assert not any(R1[i] for i in (0,2,3))
 P,Q0=Q[1],Q[5]
 A1=(R1[4]-9*R1[5])
 
 
 E=A1.resultant(P,2);E2=R1[5].resultant(P,2)
 g=Q0.resultant(E,1).gcd(Q0.resultant(E2,1))
 
 m=u**2+10*u+15
 assert g==(u+2)**3*m**3*(u+4)**7*u**8
 assert P.derivative(2)==13*v
 assert Q0==u**5+3*u**4+10*u**3*v+11*u**3+u*u*v+9*u**2+4*u*v**2+13*u*v+u+16*v*v+v+4
 assert Q0.subs({'v':0})==(u+2)*m*(u+4)**2 and P.subs({'v':0})==11*(u+2)*m*(u+4)**2
 for val,r in [(0,(v+8)**2),(-2,v),(-4,v)]:
  assert gcd([h.subs({'u':val})for h in [Q0,E,E2]])==r
 assert not (Q0%m)%v
 assert (Q0%m//v).resultant(E%m,1)%m==10*u+3
 for val in [-2,-4]:
  assert gcd([f.subs({'u':val,'v':0})for f in [R1[1],R1[4],R1[5]]])==1
 assert R1[1].subs({'v':0}).resultant(R1[4].subs({'v':0}),2)%m==12*u
 assert P.subs({'u':0,'v':9})==15*w
 print("Quartic direction, second layer PASS")
 

def local():
 def buildloc():
  R=nmod_mpoly_ctx.get(('u','z','v','w','b','c','t'),17)
  u,z,v,w,b,c,t=R.gens()
  O=u*0
  P=build(u,z,v,w,O+1,b,c)
  P[15]+=t
  return R,high(P)[0]
 R,H=buildloc()
 u,z,v,w,b,c,t=R.gens()
 O=u*0
 wt=[1,1,2,1,1,2,1]
 def sub(H,f,n):
  p=O
  for key,j in H.to_dict().items():
   if sum(l*x for l,x in zip(wt,key))>n:continue
   g=O+j
   for i,k in enumerate(key):
    if k:
     g=g*f[i]**k
     if not g:break
   p+=g
  return R.from_dict({k:q for k,q in p.to_dict().items()if sum(i*j for i,j in zip(k,wt))<=n})
 def series(n):
  f=[u,z,v,w,O,O,O]
  for j in range(1,n+1):
   A,C,T=[sub(H[i],f,j)for i in (0,2,3)]
   f[4]-=A/10
   f[5]-=C/5
   f[6]-=T
  return [sub(h,f,n)for h in H]
 
 L=series(5)
 assert not any(L[i] for i in (0,2,3))
 P=L[4]-9*L[5]
 assert not P%(w*w)
 assert R.from_dict({k:h for k,h in P.to_dict().items() if sum(i*j for i,j in zip(k,wt))<=3})==8*w**3
 assert all(sum(i*j for i,j in zip(k,wt))==3 or k[3]>=2 for k in P.to_dict())
 M=[[h.derivative(i).subs({'u':0,'z':0,'w':0,'v':0,'b':0,'t':0})%(c*c-5)for i in (0,1,3,4,5,6)]for h in H]
 assert M[0]==[O,O,10*c,O+10,O,O] and M[2]==[O,O,O,O,O+7,O]
 assert M[3][5]==1 and M[3][2]==11 and M[3][3]==15*c
 W=[]
 for i in (1,4,5):
  W.append([(M[i][j]-M[i][3]*M[0][j]/10 -M[i][5]*(M[3][j]-M[3][3]*M[0][j]/10))%(c*c-5)for j in range(3)])
 assert W==[[O+15,O+9,8*c],[O+12,O+14,O],[O+7,O+11,9*c]]
 print("Implicit odd and cubic layers PASS")
 

def c_limit():
 
 
 R=nmod_mpoly_ctx.get(('v','l','s','w','b','c','t'),17); v,l,s,w,b,c,t=R.gens()
 O=l*0;I=O+1
 P=build(-4*s,s,v*s*s,w,I,b,c)
 P[15]+=t
 H=high(P)[0]
 def red(h):
  return h%(l*l-5)
 def coeff(h,n):
  return R.from_dict({(i,j,0,0,0,0,0):u for (i,j,k,*_),u in h.to_dict().items() if k==n})
 def trim(h,n):
  return red(R.from_dict({k:x for k,x in h.to_dict().items() if k[2]<=n}))
 def evaln(h,j,X):
  vals=[I]*4
  powers=[[I]+[XX]for XX in X]
  z=O
  for idx,a in h.to_dict().items():
   if idx[2]+idx[3]+idx[4]+idx[6]>j:continue
   q=v**idx[0]*s**idx[2]
   for i,r in enumerate(idx[3:]):
    if not r:continue
    while len(powers[i])<=r:powers[i].append(trim(powers[i][-1]*X[i],j))
    q=trim(q*powers[i][r],j)
    if not q:break
   z+=a*q
  return coeff(red(z),j)
 def double(n):
  X=[O,O,l,O]
  for j in range(1,n+1):
   h=[evaln(hh,j,X)for hh in H]
   # M from direct derivatives c0^2=5;
   # F9,17 give [10 l,10;15 l,7] det= -80l
   dw=red(-(h[1]-7*h[0]/10)*l/(8*5))
   db=red(-h[0]/10-l*dw)
   dc=red(-h[2]/7)
   dt=red(-h[3]-11*dw-15*l*db)
   X=[red(x+y*s**j)for x,y in zip(X,(dw,db,dc,dt))]
   L=[evaln(hh,j,X)for hh in H]
   assert not any(L[:4]),(h,L)
   assert L[4]==(6*l if j==3 else O)
 double(3)
 print("Nonzero c direction PASS")
 

if __name__=="__main__":
 baseline();certificate_bounds();b_limit();b_jacobian();local();a_limit();c_limit()

