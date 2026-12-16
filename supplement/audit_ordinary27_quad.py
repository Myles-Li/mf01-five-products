"""Independent arithmetic for the ordinary charts. Lists are ascending."""
if not __debug__:raise RuntimeError("enable assertions")
p=13
def product(a,b):
 v=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):v[i+j]=(v[i+j]+x*y)%p
 return v
def pad(a,n):return a+[0]*(n-len(a))
def difference(a,b):
 n=max(len(a),len(b))
 return [(x-y)%p for x,y in zip(pad(a,n),pad(b,n))]
def root(a):
 assert len(a)%2==1 and a[-1]==1
 n=len(a)//2
 b=[0]*n+[1]
 for i in range(n-1,-1,-1):
  current=product(b,b)[i+n]
  b[i]=((a[i+n]-current)*7)%p
 assert not any(difference(product(b,b),a)[n:])
 return b
def proj(a,B):
 a=pad(a,9)
 assert not any(a[9:])
 d=difference(a,[(a[8]*x)%p for x in B])
 assert d[7]==0
 return [d[6],d[5],(d[3]-7*B[7]*d[4])%p]
def build(k,point):
 a,b,c,d,e,g=point
 Q=[e,d,c,b,a,1]
 P=[0]*(13-k)+Q
 for _ in range(14+k):P=product(P,[12,1])
 P[26]=(P[26]+g)%p
 P[13]=(P[13]-2*g)%p
 S=root(P);B=root(S)
 J=difference(product(B,B),S)
 G=difference(product(S,S),P)
 L=[0]*5
 E=G.copy()
 assert not any(J[7:]) and not any(G[13:])
 for j in range(4,0,-1):
  L[j]=E[8+j]
  E=difference(E,[0]*j+[(v*L[j])%p for v in B])
 assert (L[3]-7*B[7]*L[4])%p==0
 assert not any(E[9:]) and (E[7]-B[7]*E[8])%p==0
 return L,proj(J,B),proj(E,B),proj(product(L,L),B)
def inspect(k,point):
 L,j,t,q=build(k,point)
 minor=(j[0]*t[1]-j[1]*t[0])%p
 print('point',point,'Q(1)',(1+sum(point[:5]))%p,'L',L,'j',j,'eta',t,'q',q,'minor',minor)
 return L,j,t,q,minor

def check1():
 point=[7,5,2,1,6,2]
 L,j,t,q,minor=inspect(1,point)
 assert (L,j,t,q,minor)==([0,3,1,0,0],[3,8,4],[9,10,7],[0,0,7],10)
 assert (t[0]*pow(j[0],-1,p)%p,t[1]*pow(j[1],-1,p)%p)==(3,11)
 return point
if __name__=="__main__":check1()

