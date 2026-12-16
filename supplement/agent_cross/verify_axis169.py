"""Origin chart tau>1/24: tests in F13 and local jets."""
from zeroaxis169 import *
from zeroe169 import V,Z,coefficient,root2,sq
from flint import nmod_mat
if os.name=='nt':
 ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)

def chartproof(chart,B,flag):
 (b,r,d,s,f),D=axis(chart)
 if chart=='c':
  v=r-D[9]/20
  assert not v.derivative(1)
  def sub(q):return q.compose(b,v,d,s,f).subs({'b':B})
 else:
  def sub(q):return q.subs({'b':B,'s':0})
 idx={'even':[9,17,21],'big':[9,17,'high',11,13],'edge':[9,17,18,21,'edge'],'small':[9,17,18,21,'small']}[flag]
 F=[sub(D[k])for k in idx]
 G=gb(F)
 if flag=='edge':targets=[D[20]]
 elif chart=='c' and flag=='small' and B:
  targets=[r*(r-11),d-9-r/11,f-1-5*r/11,r*(s-7)]
 else:targets=[d-9*B,f-B,D[18]]+([r]if B or chart=='c' else [])
 if chart=='c' and not B:targets=[d,f,r]
 for h in targets:
  p=reducepoly(sub(h),G)
  for j in range(4):p=reducepoly(p*p,G)
  assert not p,(chart,B,flag,h)
 print(chart,B,flag,len(G),'power 16 OK')

def test_e():
 w=[V(i)for i in [9,0,11,0,0,0,4]]
 assert not any(coefficient(w,0))
 J=nmod_mat(list(map(list,zip(*[coefficient([v+(Z if i==j else V(0))for i,v in enumerate(w)],1)for j in range(7)]))),13)
 J=J-nmod_mat([[v]*7 for v in coefficient(w,1)],13)
 K=nmod_mat([[int(J[i,j])for j in range(7)]for i in range(7)],13)
 assert K.det()==9
 for d in range(1,6):
  v=coefficient(w,d)
  x=K.inv()*nmod_mat([[k]for k in v[:7]],13)
  w=[p-int(x[i,0])*Z**d for i,p in enumerate(w)]
  print('e step',d,[(-int(x[i,0]))%13 for i in range(7)],coefficient(w,d)[7])
  assert coefficient(w,d)==[0]*7+[11*int(d==5)]

def test_triple():
 from verify_triple13 import x,P,Y,S,B,M
 cols=[P(1,9)+P(-1,9),P(1,10)-P(-1,10),P(1,9)-P(-1,9),P(1,10)+P(-1,10),x**13*M,x**13,x**8*M*10]
 T=[[int((-g%S)[k,])for k in [15,14,13,11]]for g in cols]
 assert T==[[8,0,9,12],[6,0,0,4],[0,8,0,0],[0,1,0,0],[11,0,7,11],[0,0,12,0],[0,3,0,0]]
 def mul(u,v):return [sum(x*y for k,x in enumerate(u)for j,y in enumerate(v)if j+k==i)for i in range(len(u)+len(v)-1)]
 for l in (3,9):
  c=((12*(1-l*l)+(1-l)*7)*pow(1-l,-1,13))%13;a=(c-(1-l)*7)%13
  N=mul([V(1),V(-3),V(3)+a*Z,V(-1)+(1-a)*Z],[V(1),V(3),V(3)+c*Z,V(1)+(c-l)*Z])
  S=root2(N+[V(0)]*10,16)
  g=(sq(S,21)-12*pow(8,-1,13)*sq(S,17)).truncate(5)
  assert g==Z**4*(1 if l==3 else 4)
  print('triple',l,a,c,g)

def test_big_e():
 a,b,c,d,e,f,g=nmod_mpoly_ctx.get(('a','b','c','d','e','f','g'),13).gens()
 F,L,J,E,Q=forms([a*0+1,a,b,c,d,e,f]+[0*a]*25)
 H=[F[9],F[17],J[1]-a*J[0],J[2]-(c-a*b/8)*J[0],F[18],F[21]]
 v=[a,0*a,0*a,0*a,1+0*a,0*a,0*a]
 for i,h in enumerate(H[:4]):
  assert [int(h.derivative(j).compose(*v)[(0,0,0,0,0,0,0)])for j in [3,1,5,2]]==[[2,0,0,0],[0,6,0,0],[0,0,2,0],[0,0,0,4]][i]
 for i in range(1,14):
  r=[int(h.compose(*v)[(i,0,0,0,0,0,0)]) for h in H]
  for x,j,k in [(3,0,2),(1,1,6),(5,2,2),(2,3,4)]:v[x]-=r[j]*pow(k,-1,13)*a**i
 assert [h.compose(*v)%(a**14) for h in H]==[0*a]*4+[a**13,0*a]
 print('big e branch jets',v)
def test_regular():
 a,b,c,d,e,f,i=nmod_mpoly_ctx.get(('a','b','c','d','e','f','i'),13).gens()
 m=[a*0+1,a,b,c,d,e,f];P=m+[0*a]*25
 R=root(root(P,16),8)
 def rows(p):
  F,L,J,E,Q=forms(p)
  return [F[18],F[21],F[25],L[0],L[2],L[3],2*L[3]+(R[1]-2*a)*L[2]+(a*R[2]-a*R[1]**2/4-R[3])*L[0]]
 for k in range(1,5):
  p=P[:]
  for j,x in enumerate(m):p[26-2*k+j]+=i*x/k
  print('input perturbation',2*k,[h.derivative(6)for h in rows(p)])
 F,L,J,E,Q=forms(P)
 at=lambda h:h.subs({'a':0,'b':0,'c':0,'d':0,'e':1,'f':0})
 for name,h in zip(['F9','F17','F19','F18','F21','F25','L4','L2','L1','S2'],[F[9],F[17],F[19]]+rows(P)):
  print(name,at(h),[at(h.derivative(i))for i in range(6)])
 g=0*a
 p=z=2*c/11
 for k in range(12):p=(z*(1-(a/2+a**3)*p))%(a**13);p=p%(c*c-11)
 assert int(((p*p)%(c*c-11))[(11,0,1,0,0,0,0)])==10

if __name__=='__main__':
 test_regular();test_e();test_big_e();test_triple()
 for B in (0,1):
  for flag in ('big','small','edge'):chartproof('c',B,flag)
  chartproof('e',B,'even')

