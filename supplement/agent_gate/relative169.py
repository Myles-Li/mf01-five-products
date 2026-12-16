"""Second normalization at infinity. a=1, b=T and v nonzero."""
import os,sys,ctypes
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from v169 import nmod_mpoly_ctx, forms
if not __debug__:raise RuntimeError("enable assertions")
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
T=nmod_mpoly_ctx.get(('v','a','b','t','d','e','u'),13)
z,p,q,t,d,e,u=T.gens()
a=p;b=q
I=z**0;O=0*z
F,L,J,E,Q=forms([I,p,q,t,d,e,u,z]+[O]*24)
B=[(i,0)for i in range(7)]+[(0,1),(0,2)]
W=[3*i+6*j for i,j in B]

def transform():
    theta=F[9].derivative(6).compose(z,a,b,t,d,e,u)
    c=t-(theta-2*t)/2
    h=F[9].compose(z,a,b,c,d,e,u)/2-t*u
    rho=h.subs({3:0})
    assert not (h-rho)%t
    g=u-(h-rho)//t
    def sub(v):return v.compose(z,a,b,c,d,e,g)
    assert sub(F[9])==2*(t*u+rho)
    def split(v):
        s={}
        for m,j in v.to_dict().items():
            s.setdefault((m[3],m[6]),{})[m[:3]+(0,)+m[4:6]+(0,)]=j
        return {k:T.from_dict(x)for k,x in s.items()}
    def initial(v):
        m=min(v)
        return ((v[0]-m,v[1]-m),(-rho)**m)
    def mixed(s):
        h={}
        for v,f in s.items():
            k,g=initial(v);h[k]=h.get(k,O)+g*f
        return {k:f for k,f in h.items()if f}
    eq=mixed(split(sub(F[18])/8))
    tau=mixed({(i+1,j):f for (i,j),f in eq.items()})
    assert eq[(0,3)]==1 and eq[(6,0)]==7 and tau[(7,0)]==7
    assert all(i*j==0 and i+2*j<=6 for i,j in eq)
    assert all(i*j==0 and i+2*j<=7 for i,j in tau)
    from functools import lru_cache
    @lru_cache(None)
    def reduce(i,j):
        if i*j:
            k,f=initial((i,j))
            return tuple(f*x for x in reduce(*k))
        if (i,j) in B:return tuple(I if v==(i,j)else O for v in B)
        r,lead=(eq,(0,3))if j>=3 else (tau,(7,0))
        s=[O]*9
        for k,h in r.items():
            if k==lead:continue
            n=reduce(i-lead[0]+k[0],j-lead[1]+k[1])
            s=[x-(h/r[lead])*y for x,y in zip(s,n,strict=True)]
        return tuple(s)
    def block(v,i=0,j=0):
        s=[O]*9
        for (l,m),h in split(v).items():
            s=[x+h*y for x,y in zip(s,reduce(l+i,m+j),strict=True)]
        return s
    assert not any(block(sub(F[9])))and not any(block(sub(F[18])))
    return sub,block,c,g

def write(out,w,v):
    print(w,sum(map(len,v)),file=out)
    for i,y in enumerate(v):
        for (Z,P,Q,L,D,E,U),x in y.to_dict().items():
            assert not L and not U
            assert 7*Z+P+2*Q+4*D+5*E+W[i]==w
            print(i,Z,D,E,Q,int(x),file=out)


def generate():
    sub,block,c,g=transform()
    with (here/'relative169.txt').open('w')as out:
        print(9,27,*W,file=out)
        for j in (17,21,25):
            v=sub(F[j])
            for i,(k,l)in enumerate(B):write(out,j+W[i],block(v,k,l))
    with (here/'targets169.txt').open('w')as out:
        vals=[I,c,d,e,g,z]
        for j,f in zip([0,3,4,5,6,7],vals,strict=True):write(out,j,block(f))
    print('27 rows and six RHS OK')
if __name__=="__main__":generate()
