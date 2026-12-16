"""Small universal fibres for the normalized ordinary systems.
Evaluates the polynomial matrices at a given ground-field base, not a search."""
from ordinary27_closed import system,data
from ordinary27_five import transform,rows
from verify_ordinary27_zero import root,wt
from flint import nmod_mat
from functools import lru_cache

if not __debug__:raise RuntimeError("enable assertions")
W=(9,17,18,19,21,25,29,36,11)
small=(3,5,6);mid=(1,3,5,6)
def mat(rows):return nmod_mat(rows,13)
@lru_cache(None)
def mons(w,n):
 if not w:return ((),) if n==0 else ()
 return tuple((i,)+r for i in range(n//w[0]+1)for r in mons(w[1:],n-i*w[0]))
def mul(x,y):return tuple(a+b for a,b in zip(x,y,strict=True))
def deg(x,w):return sum(a*b for a,b in zip(x,w,strict=True))
def proj(m,ix):return tuple(m[i]for i in ix)
def piv(A):
 L,r=A.rref()
 return [next(i for i,u in enumerate(line)if u)for line in L.tolist()[:r]]
def top_data(eq,coords,with_norm=True):
 w=proj(wt,coords)
 out=[]
 for f,d in zip(eq,W,strict=True):
  if d in (29,36) or (d==11 and not with_norm):continue
  terms={proj(m,coords):int(c)for m,c in f.to_dict().items() if deg(proj(m,coords),w)==d}
  out.append((d,terms))
 return out
@lru_cache(None)
def plan(coords,with_norm=True):
 T,eq=system(1,0)
 w=proj(wt,coords)
 top=top_data(eq,coords,with_norm)
 H=[];use=[];keep=[]
 for n in range(50):
  M=mons(w,n);idx={m:i for i,m in enumerate(M)}
  rows0=[];keys=[]
  for j,(d,ts) in enumerate(top):
   for u in mons(w,n-d):
    row=[0]*len(M)
    for m,x in ts.items():row[idx[mul(m,u)]]=x
    rows0.append(row);keys.append((j,u))
  if rows0:
   a=mat(rows0);I=piv(a);J=piv(a.transpose())
   assert len(I)==len(J)
   use.extend(keys[i]for i in J)
  else:I=[]
  keep.extend(m for i,m in enumerate(M)if i not in I)
  H.append(len(M)-len(I))
  if len(H)>=max(w) and not any(H[-max(w):]):break
 else:raise RuntimeError("top failed to terminate")
 assert sum(H)==len(keep)
 print("coordinates",coords,"normalization",with_norm,"total",sum(H),"Hilbert",H,flush=True)
 return n,use,keep,top
def specialize(f,ex):
 raw=f.subs(ex)
 return {proj(m,small):int(c)for m,c in raw.to_dict().items()}
def make_actions(eq,point):
 ex=dict(zip((0,1,2,4),point,strict=True))
 D,use,B,top=plan(small)
 assert top==top_data(eq,small)
 fs=[specialize(f,ex)for f in eq]
 h=fs[:6]+fs[-1:]
 ww=proj(wt,small)
 M=[m for i in range(D,-1,-1)for m in mons(ww,i)]
 idx={m:i for i,m in enumerate(M)}
 a=[]
 for j,u in use:
  row=[0]*len(M)
  for m,x in h[j].items():row[idx[mul(m,u)]]=x
  a.append(row)
 red,r=mat(a).rref()
 P=piv(red)
 assert len(M)-r==len(B) and {M[i]for i in range(len(M))if i not in P}==set(B)
 nn=len(B)
 I=mat([[int(i==j)for j in range(nn)]for i in range(nn)])
 normal=dict(zip(B,I.tolist()))
 for i,l in zip(P,red.tolist(),strict=True):normal[M[i]]=[-int(l[idx[m]])for m in B]
 A=[]
 for j in range(len(ww)):
  x=tuple(int(i==j)for i in range(len(ww)))
  A.append(mat([normal[mul(m,x)]for m in B]).transpose())
 @lru_cache(None)
 def mon(m):
  if not any(m):return I
  i=next(i for i in range(len(m)) if m[i])
  return A[i]*mon(tuple(v-(j==i)for j,v in enumerate(m)))
 def ev(f):
  v=I*0
  for m,c in f.items():v+=mon(m)*c
  return v
 # Validate each retained monomial applied to 1 in the final quotient via its defining column.
 relations=[x*y-y*x for i,x in enumerate(A)for y in A[i+1:]]+[ev(f)for f in fs]
 def span(L):
  R,d=mat([v for x in L for v in x.transpose().tolist()]).rref()
  return mat(R.tolist()[:d]).transpose()if d else I*0
 S=span(relations)
 for _ in range(nn):
  N=span([S]+[a*S for a in A])
  if N.rank()==S.rank():break
  S=N
 else:raise RuntimeError("rank did not stabilize")
 for i,m in enumerate(B):
  v=mon(m).tolist()
  diff=mat([[int(u[0])-int(i==j)]for j,u in enumerate(v)])
  assert span([S,diff]).rank()==S.rank()
 return nn-S.rank(),ev,S,ex
def last_matrix(k):
 T,F,P,H,G,R=data(k)
 from lastgate import forms
 _,L,J,E,q=forms(P)
 C=root(H,8)
 z=T.gens()[0]
 A,U,N,tr=transform(C,L)
 r=L[0]
 # Unscaled A formulation: no denominators; z!=0 follows from the cuts.
 return [[0*z+x for x in v]for v in rows(r,A,U,N,tr(J),tr(E))]
def fibre(k,t,point):
 T,eq=system(k,t)
 dim,ev,S,ex=make_actions(eq,point)
 if not dim:return 0,0
 B=last_matrix(k)
 n=S.nrows()
 # Each input row gives n columns in a direct sum of five copies.
 L=[]
 for row in B:
  blocks=[ev(specialize(x,ex)).transpose().tolist()for x in row]
  L.extend([sum(items,[])for items in zip(*blocks,strict=True)])
 for j in range(5):
  for v in S.transpose().tolist():L.append([0]*(n*j)+v+[0]*(n*(4-j)))
 return dim,5*n-mat(L).rank()
def verify():
 for K,want in ((small,18),(mid,232)):
  assert len(plan(K)[2])==want
 assert len(plan(mid,False)[2])==407
 for k in (1,2,3):
  for t in (0,2):
   T,eq=system(k,t)
   for K in (small,mid):assert plan(K)[3]==top_data(eq,K)
   if k<3:
    v=((1,7,5,2,1,6,2),(1,1,10,12,9,7,8))[k-1]
    # Lambda has weight 11, inverse of the unit action over F13.
    lam=(1+int(eq[-1](*v)))%13
    assert lam
    target=[(x*pow(lam,d,13))%13 for x,d in zip(v,wt)]
    assert not any(f(*target)for f in eq)
    p=proj(target,(0,1,2,4))
    d,s=fibre(k,t,p)
    print("passing high fibre",k,t,p,"length",d,"final cokernel",s,flush=True)
    assert d>=1 and s==0
   else:
    d,s=fibre(k,t,(1,0,0,0))
    print("test fibre",k,t,d,s,flush=True)
    assert not d
if __name__=="__main__":verify()
