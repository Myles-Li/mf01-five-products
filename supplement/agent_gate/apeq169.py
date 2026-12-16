"""Two-sided finite endpoint, equal AP. Response arithmetic modulo 13 and 169."""
from pathlib import Path
import os,sys,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import nmod_poly as P,nmod_mpoly_ctx,nmod_mat
from verify_triple_d13 import roots,droot
A=P([0,1],169);I=A**0
def side(a,b):
 w=[I,13*A,a+91*A**2,b+13*A*a+455*A**3]+[I*0]*9
 for _ in range(13):
  for j in range(12,0,-1):w[j]-=A*w[j-1]
 return roots(w)
def diff(f):
 assert all(int(i)%13==0 for i in f-int(f[0]))
 return P([int(i)//13 for i in f-int(f[0])],169)
def down(a):return P([int(i) for i in a],13)
h,_=side(I,0)
a=-diff(h[10]);b=-diff(h[9])/10
h,d=side(I+13*a,13*b)
assert not h[9] and not diff(h[10])
def db(u,q,b1):
 f=[I*0]*3+[9*I+13*b1]+[I*0]*9
 for _ in range(13):
  for j in range(12,0,-1):f[j]-=A*f[j-1]
 dh=droot(u,f);dd=droot(q,dh)
 return dh,dd
h1,d1=db(h,d,0)
b11=-diff(h1[9])/10
h1,d1=db(h,d,b11)
assert not diff(h1[9])
x=down(A)
p,s,v,w,u,r=[down(diff(f))for f in (d[5],h[11],d[6],d[7],d1[5],d1[6])]
assert v.derivative()==x*p.derivative()
assert p==-6*x**9-2*x**7+4*x**3 and s==-3*x**11+2*x**9-6*x**7+x**5-2*x**3
assert v==5*x**10+8*x**8+3*x**4 and w==2*x**9+11*x**7+x**5+8*x**3
assert u==10*x**10+3*x**8+4*x**6+10*x**4+4*x**2 and r==11*x**9+8*x**7+5*x**5+10*x**3+9*x
h10t=down(diff(h1[10]))
assert h10t==8*x**9+9*x**7+2*x**5+x
z=r+9*(s-h10t)-x*(u+8*v/7)-w/3
assert z==3*x**9+4*x**7+7*x**5+7*x**3
print('responses',p,s,v,w,u,r,h10t,z)
B=(x*x-1)**4
cols=[-2*(B**2//(x-1)**i%B)for i in [5,6,7]]
assert [[int(y[i])for i in [7,6,5,3]] for y in cols]==[[7,7,5,8],[1,8,11,1],[4,5,10,9]]
P0=x**4+6*x**2+7
assert p.derivative()==11*x*x*(x*x+1)*P0
assert P0.gcd(P0.derivative()*p*s.derivative()*w.derivative())==1
def gate():
 Y=x*x-1
 S=Y**8
 def G(f):
    g=f%S;l,e=divmod(g,B)
    return [int(w[i])for w,i in [(g,15),(g,14),(g,13),(l,3),(e,7),(l,4),(l,2),(l,1),(e,6),(e,5),(e,3)]]
 def P(i):return S**2//(x-(1 if i>0 else -1))**abs(i)
 basis=[P(9),P(-9),P(-10),x**13*Y**3,x**13]
 C=nmod_mat([G(q)[:5]for q in basis],13).transpose().inv()
 out=[]
 for i in [11,-11]:
    a=[int(v)for v in (-C*nmod_mat(5,1,G(P(i))[:5],13)).entries()]
    out.append(a+G(P(i)+sum(t*c for t,c in zip(a,basis)))[5:])
 assert out==[[8,1,12,1,11,3,4,2,0,9,9],[6,3,12,1,11,0,3,2,0,9,9]]
 print('gate adjustments',out)
gate()
def jets(t):
 aslist=lambda y:[x**0*int(y[j])for j in range(12)]
 h,q=roots(aslist(1+x*x))
 cols=[]
 for f in [x**2,x**3,-x**4*(1-t*x)**12,12*x**5*(1-t*x)**11]:
  dh=droot(h,aslist(f));dq=droot(q,dh)
  cols.append([int(y[0])for y in [dq[5],dh[9],dh[10],dh[11],dq[6],dq[7]]])
 C=nmod_mat(cols,13).transpose()
 u=nmod_mat([[int(C[i,j])for j in range(3)] for i in range(3)],13)
 r=(u.inv()*nmod_mat([[-int(C[i,3])] for i in range(3)],13)).entries()
 return list(map(int,r)),list(map(int,(C*nmod_mat(4,1,r+[1],13)).entries()))
assert jets(5)==([7,12,11],[0,0,0,11,6,3])
assert jets(8)==([6,12,2],[0,0,0,11,7,3])
print('diagonal jets and exceptional polynomial checked')
T=nmod_mpoly_ctx.get(('X','Y'),13)
X,Y=T.gens()
def at(f,Z):return sum((int(y)*Z**i for i,y in enumerate(f)),X*0)
def divided(f):return (at(f,X)-at(f,Y))//(X-Y)
def res(a,b):return a.resultant(b,1)
d1,d2,d3=list(map(divided,(p,s,v)))
assert res(d1,d2).gcd(res(d1,d3))==X**6*(X**2+1)**2
for j in [0,5,8]:
 a,b,c=[f.subs({'X':j})for f in (d1,d2,d3)]
 g=a.gcd(b).gcd(c)
 assert not (Y-j)**3%g
assert at(s,X).gcd(res(at(s,Y),d1))==X**3
assert not p%x**3 and all(divided(f)*(X-Y)==at(f,X)-at(f,Y) for f in (p,s,v,z))
assert s.gcd(p//x**3)==1
h=p//x**3
assert h.gcd(h.derivative()*v)==1
assert at(h,X).gcd(res(at(h,Y),divided(z)))==1
print('distinct-center gcd checks passed')
