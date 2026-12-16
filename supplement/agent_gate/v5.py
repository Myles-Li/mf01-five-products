"""Input generator for the direct v^d check in the inner quartic."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frob_square import *
T=nmod_mpoly_ctx.get(('a','p','b','c','v'),13);a,p,b,c,v=T.gens()
o=0*a;I=o+1
R=[I,4*a,6*a*a+p,4*a**3+b+2*p*a,a**4+p*a*a+a*b+c,v]
S=[I]
for i in range(1,16):S.append(((R[i] if i<6 else o)-conv(S,S,i))/2)
G=product_poly(S,S)
f,g,i,j,k=G[16],G[18],G[19],G[20],G[21]
h=(i-10*b*f+a*g)//v

assert h*v==i-10*b*f+a*g
for w,P in zip((14,16,18,20,21),(h,f,g,j,k)):
 print(w,len(P))
 for m,t in P.to_dict().items():print(int(t),*m)
