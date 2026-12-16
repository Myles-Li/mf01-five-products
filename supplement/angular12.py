"""Leading equations at the quartic and even square directions."""
from quartic_jets import fast
from pathlib import Path
from flint import fmpq_mpoly
from lastgate import *
def angular(cache=True):
    T=fmpq_mpoly_ctx.get(('z','u','a','v'))
    W=(1,1,2,3)
    if cache:return [fmpq_mpoly(Path(f'tmp/Hq{i}.txt').read_text(),T)for i in range(4)]
    H,_=fast(30,True,True)
    L=[]
    for k,h in zip((5,9,13,30),H):
        assert min(weight(m,W)for m in h.monoms())==k
        L.append(T.from_dict({m:c for m,c in h.to_dict().items() if weight(m,W)==k}))
    return L
def rank(F,d,w,D=75,p=103,extra=None):
    T=fmpq_mpoly_ctx.get(tuple('q'+str(i) for i in range(1,len(w))))
    V=[T.constant(1),*T.gens()]
    if extra:F=F+[extra[1]];d=list(d)+[extra[0]]
    H={k:h.compose(*V)for k,h in zip(d,F)}
    assert len(H)==len(F)
    path='tmp/angle12.txt';write(path,H,w[1:],p,w[0])
    s=run(path,w[1:],D,w[0],exe='extended')
    return [int(x.split()[2])for x in s.splitlines() if 'dim_bound' in x]
