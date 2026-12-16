"""Remaining ordinary branches over the algebraic closure of F13."""
from itertools import combinations
from verify_ordinary27_linear import prepare,conv,degree,determinant,wt,write13
import subprocess,argparse
if not __debug__:raise RuntimeError("enable assertions")
# Columns after RHS correspond to G_12, G_10, G_9, G_8.
def columns(k):
 T,rows,h,B,V,cols,F,L,J,E,q,P=prepare(k)
 z,a,b,c,d,e,g=T.gens()
 gamma=g*z**13
 G={i:conv(h,h,19+i)-P[19+i]for i in [1,3,4,5]}
 M=[]
 # Vanishing upper coefficients, integrating factor and Taylor conditions.
 for i,r in enumerate(rows):
  M.append([r[0]*g*z**(13 if i<4-k else 1+k)]+r[1:])
 I=z**0;o=0*z
 M.extend([[G[j]]+[I if j==l else o for l in [1,3,4,5]] for j in [1,3,4,5]])
 M.append([k*(-z)**(1+k)*e*h[16]+2*k*h[k+3]*gamma]+[col[k+3]for col in cols])
 return T,M,B,F,L,J,E,q

def extras(T,M,cap):
 z,_,_,_,_,e,g=T.gens()
 ex=[]
 for idx in combinations(range(len(M)),len(M[0])):
  f=determinant([M[i]for i in idx])
  if not f:continue
  for v in (z,e,g):
   while not f%v:f=f//v
  if degree(f)<=cap:ex.append(f)
 return ex
def cases(k,mode,cap=25):
 T,M,B,F,L,J,E,q=columns(k)
 r,_,s,t=L
 c=B[1]/2
 p=(B[2]-c*c)/2
 b=(B[3]-2*c*p)/2
 A=s-p*r
 H=t-b*r
 if mode in ('quad','quad_high'):
  extra=[r]
  if mode=='quad':extra.append(J[0]*E[1]-J[1]*E[0])
  reduced=[[m[0]]+m[2:]for m in M[:4]+M[5:]]
  reduced[4][0]=s # G_10=L_2 once L_4=L_3=0
 elif mode=='double':
  extra=[A,H]
  u=B[2]+B[1]*c+p
  v=B[3]+B[2]*c+B[1]*p+b
  reduced=[[m[0],m[1]+u*m[2]+v*m[3],m[4]]for m in M]
 else:raise ValueError(mode)
 return list(F.values())+extra+extras(T,reduced,cap)

