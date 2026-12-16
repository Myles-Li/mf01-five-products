"""Exact F13[x] coefficient and residue tests for g small, M reducing to a square."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx as T,nmod_poly as Poly,ctx
from math import comb
ctx.threads=1

R=T.get(('d5','d4','d3','d2','d1'),13)
v=R.gens()[::-1]
I=v[0]**0
O=0*I
d=[I]+list(v)+[O]
h=[I]
for i in range(1,17):
    if i<=6:h.append(sum(d[k]*d[i-k] for k in range(i+1)))
    else:
        h.append(-sum(h[k]*h[i-k] for k in range(1,i))/2)
        d.append((h[i]-sum(d[k]*d[i-k] for k in range(1,i)))/2)
eq=h[11:15]
eq0=eq+[h[16]+d[1]*h[15]]
eq1=eq+d[7:9]

def lt(f):return f.monomial(0)
def wt(m):return sum((5-i)*e for i,e in enumerate(m))
def div(a,b):return all(s>=t for s,t in zip(a,b))
def lcm(a,b):return tuple(map(max,a,b))
def mul(a,b):return R.from_dict({tuple(s-t for s,t in zip(a,b)):1})
def groebner(eq,target,maxw):
    piv={}
    g={}
    ls={}
    ls1=[]
    def reduce(f):
        while f:
            m=lt(f)
            if m not in piv:
                for i in ls1:
                    if div(m,ls[i]):
                        piv[m]=mul(m,ls[i])*g[i]
                        break
                else:return f
            f-=piv[m]*f.leading_coefficient()
        return f
    queue={w:[] for w in range(maxw+1)}
    for f in eq:queue[wt(lt(f))].append(f)
    for w in range(maxw+1):
        for f in queue[w]:
            if isinstance(f,tuple):
                i,j,m=f
                if any(k!=i and k!=j and div(m,ls[k]) and lcm(ls[i],ls[k])!=m and lcm(ls[j],ls[k])!=m for k in ls1):continue
                f=mul(m,ls[i])*g[i]-mul(m,ls[j])*g[j]
            f=reduce(f)
            if not f:continue
            n=lt(f)
            i=len(g)
            ls[i]=n
            g[i]=f/f.leading_coefficient()
            for j in ls1:
                m=lcm(n,ls[j])
                if wt(m)<=maxw:queue[wt(m)].append((i,j,m))
            ls1.append(i)
        for f in target:
            if wt(lt(f))==w:
                assert not reduce(f)
    return g,piv,reduce

def test(j,sys):
    # d1,...,d(j-1) specialized to zero.
    ds=[O if i>5-j else v[4-i]for i in range(5)]
    def sub(f):return f.compose(*ds)
    E=[sub(f)for f in sys if sub(f)]
    targets=[sub(h[l])*d[j]**((42-l)//j)for l in [15,16]]
    ans=groebner(E,targets,42)
    for f in targets:
        assert f and not ans[2](f)
    print("case",0 if sys==eq0 else 1,"j",j,"powers",[(42-l)//j for l in [15,16]],"basis",len(ans[0]),"cached",len(ans[1]))
    import gc
    del ans
    gc.collect()
for sys in [eq0,eq1]:
    for j in range(1,5):test(j,sys)
