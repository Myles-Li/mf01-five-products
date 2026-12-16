"""Polynomial multiplication tables on a common set of fibre representatives.
No divisions that depend on the retained coefficients.
"""
from fiber_core import *
from flint import fmpq_mat,nmod_mat,nmod_mpoly_ctx
def split(a,b,p=0):
    R,w,P=inputs(a,b,(),p)
    F=forms(P)[0]
    S=nmod_mpoly_ctx.get(('u','v','h'),p) if p else fmpq_mpoly_ctx.get(('u','v','h'))
    def collect(f):
        out={}
        for m,c in f.to_dict().items():
            t=m[2:3]+m[4:]
            out.setdefault(t,{})[m[:2]+m[3:4]]=int(c)if p else c
        return {t:S.from_dict(z)for t,z in out.items()}
    return S,{i:collect(f) for i,f in F.items()}
def tables(a,b,p=0,point=None):
    n=33-a-b
    w,B,rules,hist=core(n)
    S,F=split(a,b,p)
    if point is not None:
        F={i:{m:S.constant(int(v(*point)) if p else v(*point)) for m,v in h.items()} for i,h in F.items()}
    Z=S.constant(0);O=S.constant(1)
    def cf(c):return int(c.p)*pow(int(c.q),-1,p)%p if p else c
    def mon(i):return tuple(int(j==i)for j in range(len(w)))
    E=[mon(i)for i in range(len(w))]
    def combine(a,v,b):
        for m,c in b.items():
            h=a.get(m,Z)+v*c
            if h:a[m]=h
            elif m in a:del a[m]
    normal={m:{m:O} for m in B}
    def reduce(g):
        y={}
        for m,v in g.items():combine(y,v,normal[m])
        return y
    # Lift the few minimal leading monomials using the rational core.
    # Non-minimal ones follow from multiplication by a variable.
    minima=[]
    for t in sorted(rules,key=lambda m:(weight(m,w),m)):
        j=next((i for i,v in enumerate(t) if v and sub(t,E[i])in rules),None)
        if j is not None:
            g={plus(m,E[j]):v for m,v in normal[sub(t,E[j])].items()}
        else:
            minima.append(t)
            H,R=rules[t]
            g={}
            for (i,r),c in R.items():
                combine(g,-cf(c),{plus(m,r):v for m,v in F[i].items()if weight(m,w)<i})
            for m,c in H.items():
                if cf(c):g[m]=-S.constant(cf(c))
        normal[t]=reduce(g)
    def check(h,k):
        for m,v in h.items():
            assert all(weight(e,(1,2,4))+weight(m,w)<=k for e in v.monoms())
    for t,h in normal.items():check(h,weight(t,w))
    actions=[{m:normal[plus(m,e)]for m in B}for e in E]
    input_rows=[reduce(f)for f in F.values()]
    return S,w,B,actions,input_rows,minima

def at(a,b,coords=(1,2,3),p=0,pre=None):
    S,w,B,M,H,L=pre if pre else tables(a,b,p,coords)
    def row(h):
        return [((int(h[m](*coords))if p else h[m](*coords)) if m in h else 0) for m in B]
    def matrix(rows):return nmod_mat(rows,p) if p else fmpq_mat(rows)
    A=[matrix([row(Mi[m]) for m in B])for Mi in M]
    K=matrix([row(h)for h in H])
    for i,j in [(i,j) for i in range(len(A))for j in range(i)]:
        C=A[i]*A[j]-A[j]*A[i]
        K=matrix(K.tolist()+C.tolist())
    r=K.rank()
    return r,len(B),A,K
def closure(A,K,p=0):
    def matrix(rows):return nmod_mat(rows,p) if p else fmpq_mat(rows)
    hist=[]
    while True:
        E,r=K.rref()
        if hist and r==hist[-1]:return hist,E
        hist.append(r)
        if r==K.ncols() or r==0:return hist,E
        U=matrix(E.tolist()[:r])
        K=matrix(U.tolist()+[v for T in A for v in (U*T).tolist()])
if __name__=='__main__':
    for a,b in cases:
        M=tables(a,b,103)
        print(a,b,'minimal rules',len(M[-1]),'input rows',sum(bool(h)for h in M[-2]),'test',at(a,b,p=103,pre=M)[:2],flush=True)
