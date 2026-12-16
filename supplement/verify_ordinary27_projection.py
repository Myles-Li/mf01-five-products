"""Common finite projection, over F13bar. All calculations from P or two formal roots."""
from flint import nmod_mpoly_ctx, nmod_poly
from itertools import combinations, permutations
from math import comb
from lastgate import forms
from verify_ordinary27_zero import data_gen,prod
if not __debug__: raise RuntimeError("enable assertions")
def det(M):
 n=len(M)
 total=0*M[0][0]
 for s in permutations(range(n)):
  a=(-1)**sum(s[i]>s[j] for i,j in combinations(range(n),2))
  for i,j in enumerate(s):a=a*M[i][j]
  total+=a
 return total
def R(*args):return nmod_mpoly_ctx.get(tuple(args),13).gens()
def coef(k,i,j):
 if i==0 or j>k:return 0
 return (-1)**(j+1)*comb(i+j-1,j)*comb(i+k,k-j)
def shape(k):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 m=P[:7][::-1]
 h=lambda j: sum(coef(k,i,j)*m[i]*z**(i+j)for i in range(1,7))
 assert g==sum(m[i]*z**i*(1+sum(coef(k,i,j)for j in range(1,k+1)))for i in range(7))
 W=m[::-1]+[h(j)for j in range(1,k+1)]
 assert W[0]==1
 v=[z**0]+[z*0]*12+[-z**13]
 U=prod(W,v,32); U[19]-=g*z**13
 assert U==P
 t=nmod_poly([0,1],13)
 # First-order term in the normalized root near the cubic square
 s=[coef(k,1,j)for j in range(1,k+1)]
 V=(t**14+sum(y*t**(12-j)for j,y in enumerate(s))-1-sum(s))/2
 g12=int((V**2%(t**13-1))[12])
 assert g12==(12,8,12)[k-1]
 x=(-coef(k,2,1)*pow(2*coef(k,1,1),-1,13))%13
 H=[(coef(k,1,j)*2*x+coef(k,2,j))%13 for j in (1,2,3)]
 q9=(H[2]+2*x*H[1])%13
 assert (x,H[0],q9)==((12,0,0),(3,0,11),(7,0,12))[k-1]
 print('k, square x^12, critical center, odd row 9:', k,g12,x,q9)
def square():
 a,b,c=R('A','B','C')
 N=prod([a**0,a,b,c],[a**0,a,b,c],6)
 j=forms(N+[0*a]*26)[0][9]
 assert j==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
 L=N[2]**2+N[4]
 assert L==(a*a+2*b)**2+b*b+2*a*c
 assert L.subs({0:0})==5*b*b and j.subs({0:0,1:0})==8*c**3
 assert j.subs({0:1,1:0}).gcd(L.subs({0:1,1:0}))==1
 assert j.subs({0:1,2:0}).gcd(L.subs({0:1,2:0}))==1
 print('square: ABC nonzero')
def quad():
 b,t,s=R('b','t','s')
 unit=b**0;o=0*b
 N=prod([unit,o,t],prod([unit,unit,b],[unit,unit,b],4),6)
 P=N+[o]*26
 F=forms(P)[0][9]
 L=N[2]**2+N[4]
 C=(b-t)**2+t
 G=F.resultant(L,1)
 assert G and G.subs({0:0}) and G.gcd(F.resultant(C,1))==1
 M=[]
 for j in (6,5,7,13):
  Q=P.copy()
  if j==13:
   for i,x in enumerate(N):Q[13+i]+=s*x
  else:Q[j]+=s
  rows=forms(Q)[0]
  M.append([rows[w].derivative(2).subs({2:0})for w in (17,18,19,21)])
 h=det(M)
 assert G.gcd(F.resultant(h,1))==1
 print('quad: resultant',G,'coprime to both other resultants')

def even():
 c,s=R('c','s')
 one=c**0;o=0*c
 N=[one,o,one,o,-one,o,c]
 P=N+[o]*26
 f=forms(P)[0][18]
 assert f==8*c**3+4*c**2+11*c+2
 assert not forms([one]+[o]*5+[c]+[o]*26)[0][18]-8*c**3
 for i,nums in enumerate(((3,5,7,0,19),(3,5,7,9,0))):
  M=[]
  for j in nums:
   Q=P.copy()
   if j==0:
    for h,x in enumerate(N):Q[13+h]+=s*x
   else:Q[j]+=s
   rows=forms(Q)[0]
   M.append([rows[w].derivative(1).subs({1:0}) for w in (9,17,19,21,25)])
  h=det(M)
  assert h%f==(11*c*c+10,5*c+10)[i]
  assert h.gcd(f)==1
  print('even:',nums,h%f)
if __name__=='__main__':
 for k in (1,2,3):shape(k)
 square()
 quad()
 even()
 print('All listed equal-characteristic identities checked.')

