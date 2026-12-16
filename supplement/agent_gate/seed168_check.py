from pathlib import Path
import sys
from collections import Counter
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent))
from flint import nmod_poly as Poly,ctx
from lastgate import forms
ctx.threads=1
x=Poly([0,1],13)
seen=set()
summary=Counter()
def evaluate(vects,raw=False):
    F=Poly(([1]+vects[:7])[::-1],13)
    g=-int(F(1))%13
    M=(F+g)//(x-1)
    assert M*(x-1)-g==F
    H=-x**25+x**13+x**12
    P=x**12*(x-1)**14*M+g*H
    assert P==x**12*(x-1)**13*F+g*x**13
    f,L,j,e,Q=forms([P[32-k]for k in range(32)])
    assert not any(f.values())
    t=int(P[31])*pow(8,-1,13)%13
    b1=int(P[31])*10%13
    B6=(int(P[30])-6*b1*b1)*10%13
    B5=(int(P[29])-12*b1*B6-4*b1**3)*10%13
    q=[2*L[2]+(t*t-B6)*L[0],2*L[3]+2*t*L[2]-B5*L[0]]
    assert all(Q[i]==q[i]*L[0] for i in (0,1))
    k=lambda a,b:a[0]*b[1]-a[1]*b[0]
    r=L[0]*k(j,q)**2-4*k(j,e)*k(e,q)
    if raw:
        det=j[2]*k(e,Q)-e[2]*k(j,Q)+Q[2]*k(j,e)
        def pairs():
            for i in range(3):
                for l in range(i):
                    P=lambda f,g:f[l]*g[i]-f[i]*g[l]
                    yield P(j,Q)**2-4*P(j,e)*P(e,Q)
        return 0 if det else (1 if any(pairs()) else (2 if r else 3))
    return g,M,r,[int(y) for y in (L[0],L[2],L[3],*j,*e)]
values={}
for line in (root/'seed168.log').read_text().splitlines():
    if line.startswith('#raw '):
        raw=tuple(map(int,line.split()[1:]))
        assert raw not in values
        values[raw]=evaluate(list(raw),True)
    if not line or not line[0].isdigit():continue
    v=list(map(int,line.split()))
    g,M,r,out=evaluate(v)
    assert not r and not g and out==v[8:] and not v[7]
    key=tuple(v[:7])
    assert key not in seen
    seen.add(key)
    summary[bool(v[6]),all(not m%2 for f,m in M.factor()[1])]+=1
assert Counter(values.values())=={0:11,1:1,2:1,3:281}
assert {f for f,s in values.items() if s==3}==seen
assert values[(4,7,4,10,5,7,9)]==2
assert summary=={(True,True):174,(False,True):19,(False,False):88}
g,M,r,out=evaluate([4,7,4,10,5,7,9])
assert g==5 and int(r)==6 and out==[0,7,5,12,5,11,5,5,3]
print("unique records",len(seen),"g excluded",g,"R*",r,summary)
