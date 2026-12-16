"""Filtered local quotient via commuting actions on a staircase of monomials.
All integer keys are packed exponent tuples (radix 64, low bits for variable 0).
"""
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_poly,nmod_mat,fmpz_mat
from time import monotonic
from local12six import source
from last_local import middle
from lastgate import forms
from local14 import weight
W=(1,2,2,3,4,10)
U=tuple(1<<(6*i)for i in range(len(W)))
def key(m):
    assert len(m)==len(W) and 0<=min(m) and max(m)<64
    return sum(x*y for x,y in zip(m,U))
def powers(m):return tuple(m//x%64 for x in U)
def deg(m):return weight(powers(m),W)
def parents(m):return (x for x in U if m//x%64)
def main_inputs():
    F=source()
    G=F[19]+7*F[17]
    a=G.context().gens()[0]
    A=F[21]-21*F[17]
    H=[F[9],F[18],F[17],A,F[25]-105*F[17]+35*a*F[17]/2-80*A/63,G]
    return [{key(m):v for m,v in f.to_dict().items()}for f in H]
def extra_inputs():
    _,_,j,e,l=middle(12,selector=forms)
    a,b,E,C,V,g=j[0].context().gens()
    return [{key(m):v for m,v in f.compose(a,b,E,C,V-C,g).to_dict().items()}for f in j+e+l]
class Filter:
    def __init__(self,p=0,order=None,F=None):
        self.p=p
        self.order=order or (5,4,3,2,1,0)
        self.B={0}
        self.minimal=[]
        self.R={}
        self.level=0
        self.coeff=(lambda x:int(x.p)*pow(int(x.q),-1,p)%p) if p else lambda x:x
        self.poly=(lambda t:nmod_poly(t,p))if p else fmpq_poly
        self.zero=self.poly([])
        self.F=[{m:self.coeff(q)for m,q in f.items()}for f in (F or main_inputs())]
        self.depth={m:deg(m)for f in self.F for m in f}
        self.inputs={}
        for m in list(self.depth):
            while m:
                x=next(parents(m))
                self.inputs[m]=x
                m-=x
                self.depth[m]=deg(m)
        self.stats=[]
    def order_key(self,m):
        return tuple(-(m//U[i]%64)for i in self.order)
    def step(self,d,trace=False):
        assert d==self.level+1 and d<64
        start=monotonic()
        B=self.B;R=self.R;depth=self.depth
        border=set()
        for b in B:
            t=depth[b]
            for x,k in zip(U,W):
                if t+k<=d and b+x not in B:
                    border.add(b+x);depth[b+x]=t+k
        primary=sorted((m for m in border if depth[m]==d and all(m-x in B for x in parents(m))),key=self.order_key)
        columns=self.minimal+primary
        size=len(columns)
        v={m:self.poly([0]*i+[1])for i,m in enumerate(columns)}
        zeros=self.zero
        def byparent(n,x):
            r=zeros
            k=W[U.index(x)]
            for b,c in R[n]:
                if depth[b]+k>d:break
                if b+x not in B:
                    w=v[b+x]
                    if w:r+=w*c
            return r
        eq=[]
        # For non-primary border monomials reduce a nonstandard parent.
        for m in sorted(border,key=lambda y:(depth[y],self.order_key(y)),reverse=True):
            if m in v:continue
            x=next(x for x in parents(m)if m-x not in B)
            v[m]=byparent(m-x,x)
        t0=monotonic()
        # Every discrepancy for two nonstandard parents must vanish.
        # A standard parent always produces the same border vector v[m].
        paths={}
        for n in border:
            t=depth[n]
            for x,k in zip(U,W):
                if t+k<=d:paths.setdefault(n+x,[]).append(x)
        for m,edges in paths.items():
            if len(edges)==1:continue
            if m not in border and any(m-x not in border for x in parents(m)):continue
            components=[{x} for x in edges]
            for i,x in enumerate(edges):
                for y in edges[:i]:
                    if m-x-y not in B:
                        a=next(k for k in components if x in k)
                        b=next(k for k in components if y in k)
                        if a is not b:
                            a.update(b);components.remove(b)
            if len(components)==1:continue
            f=None
            for e0 in components:
                x=next(iter(e0))
                r=byparent(m-x,x)
                if f is None:f=r
                elif f!=r:eq.append(f-r)
        t1=monotonic()
        # Evaluate the equations, using the same multiplication on each prefix.
        for m,x in self.inputs.items():
            if depth[m]>d or m in v or m in B:continue
            assert m-x not in B and m-x in R
            v[m]=byparent(m-x,x)
        for f in self.F:
            r=zeros
            for m,c in f.items():
                if m in v and v[m]:r+=v[m]*c
            if r:eq.append(r)
        t2=monotonic()
        free=list(range(size))
        lift=None
        if eq:
            vals=[e.coeffs()+[0]*(size-len(e))for e in eq]
            A=nmod_mat(vals,self.p) if self.p else fmpq_mat(vals)
            C,n=A.rref()
            pivots=[next(j for j in range(size)if C[i,j])for i in range(n)]
            ps=set(pivots)
            free=[i for i in free if i not in ps]
            assert all(i>=len(self.minimal) for i in free)
            lift=[zeros]*size
            for j,i in enumerate(free):lift[i]=self.poly([0]*j+[1])
            for j,i in enumerate(pivots):lift[i]=self.poly([-C[j,h] for h in free])
        t3=monotonic()
        new=[columns[i]for i in free]
        B.update(new)
        self.minimal.extend(m for m in primary if m not in B)
        for m,q in v.items():
            if m in B:continue
            if lift is None:r=q
            else:
                r=zeros
                for i,c in enumerate(q.coeffs()):
                    if c and lift[i]:r+=lift[i]*c
            L=R.setdefault(m,[])
            L.extend((new[i],c)for i,c in enumerate(r.coeffs())if c)
        self.level=d
        end=monotonic()
        self.stats.append((d,len(new),len(B),size,len(eq),len(border),round(end-start,3)))
        if trace:print(self.stats[-1],'times',*[round(x-y,3)for x,y in zip([t0,t1,t2,t3,end],[start,t0,t1,t2,t3])],flush=True)
    def run(self,D,trace=False,limit=120):
        start=monotonic()
        while self.level<D:
            self.step(self.level+1,trace)
            if monotonic()-start>limit:break
        return self
if __name__=='__main__':
    k=Filter(103).run(33,True)
