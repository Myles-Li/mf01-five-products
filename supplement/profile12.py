"""Small sections of the centred (12,14) ideal to identify contributions.
Eliminate p4 via X=p4+Z^4; other restrictions only for diagnostics.
"""
from lastgate import *
def slice12(extra=None,D=85,p=103,l=1):
    R0,w0,P=inputs(12,14,(1,))
    R=fmpq_mpoly_ctx.get(('p2','p3','p5','p6','p7'))
    q=list(R.gens());q.insert(2,-l*R.constant(1))
    F={d:h.compose(*q) for d,h in forms(P)[0].items()}
    w=(2,3,5,6,7)
    path='tmp/lift12.txt'
    if extra:
        a,e,f,c,k=R.gens()
        b=-l*R.constant(1)
        G=sum(P[i] for i in range(1,32,2)).compose(*q)
        jets=(a,b,c,e,f,k,G)
        F.update(extra(*jets))
    write(path,F,w,p)
    s=run(path,w,D)
    return s
def small(extra=None,D=79,p=103,l=1):
    return int(slice12(extra,D,p,l).splitlines()[-1].split()[-1])
if __name__=='__main__':
    print('all',small())
    for i in (1,3,5,9):
        print('Z^',i,small(lambda a,b,*args:{i:b*0+1}),flush=True)
    print('even',small(lambda a,b,c,e,f,k,g:{3:e,5:f,7:k,8:g}))
    for i in (1,2,3,4):
        print('p3^',i,small(lambda a,b,c,e,f,k,g:{i*3+1:e**i}),flush=True)
