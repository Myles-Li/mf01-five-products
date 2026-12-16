"""The three six-row systems alone have finite open part eg != 0."""
from verify_ordinary27_zero import *
from frob_square import square_obst,determinant
from itertools import combinations
import sys

def special(k,deg=34,exe='down13'):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 ff=[f.subs({5:0})for f in F.values()]+[e-z**5,d+b*b-2*z**4]
 name=f'tmp/deep_free{k}'
 write13(name+'.txt',ff,wt)
 data=subprocess.check_output(['tmp/'+exe+'.exe',name+'.txt','6',str(deg),'1','123456','7','eg:0605600'],text=True)
 print(k,deg,data.splitlines()[-1],[x for x in data.splitlines()if x.startswith('pass ')],flush=True)
 return data

def no_g(k,exe):
 data=special(k,34,exe).splitlines()
 assert data[-1]=='variable 6 unit at weight 6'
 assert int(data[-2].split()[3])==(729,968,990)[k-1]
def square(k):
 import verify_finite27_square as vs
 x,a,b=vs.x,vs.a,vs.b
 F,j,G,L,E,last=vs.cols(13-k)
 if k!=2:G=[list(rr[:3])+[rr[4]]for rr in G]
 D=0*a
 for rows in combinations(G,4):
  D=D.gcd(F.resultant(determinant(rows),2))
 I=(a*a+2*b-2*a*(k!=2))**2+b*b-2*a*b*(k!=2)
 C=F.resultant(b*(1+a+b),2)
 assert F.resultant(I-2,2).gcd(C*D)==1
 assert D==(a**0,(a*a+4*a+10)**2*a**10,a+5)[k-1]
 print(k,'square bad-fiber resultant gcd',D.factor())
def center2():
 T=nmod_mpoly_ctx.get(('s',),13)
 s,=T.gens()
 F,j,E,proj,V=square_obst(s-2,1-2*s,s,'direct')
 z=s*0+1
 U=[proj([z*(-1)**u*comb(k-1+u,u)for u in range(13)])[0]for k in (1,2)]
 D=determinant(U)
 L=(((s-1)/2)**2-2*((s-1)/2))**2
 assert D==12*(s**5+10*s**4+7*s**3+2*s**2+11*s+5)
 assert (L-2).gcd(D*s*(s+1))==1
 print('k=2 determinant checked')
def center3():
 T,F,L,J,E,q,P=data_gen(3)
 z,a,b,c,d,e,g=T.gens()
 def ev(f):return f.compose(z**0,-2*a,a**2,0*z,0*z,0*z,0*z)
 assert all(not ev(f)for f in F.values())
 M=[[ev(f.derivative(i)) for i in range(2,7)]for f in F.values()]
 G=0*a
 for rows in combinations(M,5):G=G.gcd(determinant(rows))
 assert G==(a-1)**2*(a-7)**13
 assert G.gcd(a**4-2)==1
 assert (10**2+7)%13!=2
 print('k=3 transverse determinant gcd checked')
if __name__=='__main__':
 for k in (1,2,3):
  no_g(k,'downcross13' if '--cross'in sys.argv else 'down13')
  square(k)
 center2()
 center3()

