from zeroaxis169 import *
def centered(chart='c'):
 b,c,d,e,f,h=nmod_mpoly_ctx.get(('b','c','d','e','f','h'),13).gens()
 p=[1+0*b,b*0,b,c,d,e,f];P=p+[0*b]*6+[h*x for x in p]+[0*b]*12
 F,L,J,E,Q=forms(P)
 V={**F,20:L[0],22:L[2],23:L[3],11:J[1],13:J[2]-c*J[0]}
 V['q2']=2*L[3]-c*L[0]/4
 V['q3']=c*(-7)*L[2]/4-(e/4-7*b*c/16)*L[0]
 b,r,d,s,f,u=nmod_mpoly_ctx.get(('b','r','d','s','f','u'),13).gens()
 def ev(h,k):
  out=0*b
  for (i,j,l,m,n,o),x in h.to_dict().items():
   if chart=='e':j,m=m,j
   assert j+m+o>=k%2 and (j+m+o)%2==k%2
   out+=int(x)*b**i*r**((j+m+o)//2)*d**l*s**m*f**n*u**o
  return out
 D={k:ev(h,k if type(k)==int else 1)for k,h in V.items()}
 if chart=='c':
  v=r-D[9]/20
  return (b,r,d,s,f,u),{k:h.compose(b,v,d,s,f,u)for k,h in D.items()},v
 return (b,r,d,s,f,u),{k:h.subs({'s':0})for k,h in D.items()},r

def getG(B=1,chart='c',small=True):
 (b,r,d,s,f,u),D,v=centered(chart)
 K=[9]+([]if small else [11])
 T=[17,18,21]+(['q2','q3']if small else [13])
 P=[D[k]for k in T]
 V=[D[k]for k in K]+[x*y.derivative(5)-y*x.derivative(5)for x,y in combinations(P,2)]
 V+=[D[21]-4*(b*b+9*d)*D[17]]
 assert not any(a.derivative(5)for a in V)
 G=gb([h.subs({'b':B})for h in V])
 return D,v,G
if __name__=='__main__':
 D,v,G=getG(1,'c',False)
 print(len(G),[g.factor()for t,g in G if len(g)<4])

def reducer(G):
 one=0*G[0][1]+1
 @lru_cache(None)
 def reduce_monomial(t):
  for d,h in G:
   if divides(d,t):
    q=delta(t,d)
    return -sum((int(v)*reduce_monomial(tuple(x+y for x,y in zip(q,e)))for e,v in h.to_dict().items()if e!=d),0*one)
  return monomial(one,t)
 def reduce(h):
  return sum((int(v)*reduce_monomial(e) for e,v in h.to_dict().items()),0*one)
 return reduce
