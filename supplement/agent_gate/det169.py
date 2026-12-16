"""Express the necessary determinant equation after F9,F18 reduction."""
from relative169 import *
from time import perf_counter
def compute():
    time=perf_counter()
    sub,block,c,g=transform()
    def merge(vec):
        return sum((t**i*u**j*h for (i,j),h in zip(B,vec)),O)
    def proj(f):
        return merge(block(sub(f)))
    j,e,q=[[proj(f)for f in V] for V in (J,E,Q)]
    print('reduced columns',*[len(f)for f in j+e+q],perf_counter()-time,flush=True)
    h=[merge(block(j[i]*e[(i+1)%3]-j[(i+1)%3]*e[i])) for i in range(3)]
    print('minors',*[len(f)for f in h],perf_counter()-time,flush=True)
    D=sum((h[i]*q[(i+2)%3] for i in range(3)),O)
    v=block(D)
    print('determinant',len(D),sum(map(len,v)),perf_counter()-time,flush=True)
    with (here/'det169.txt').open('w')as out:write(out,82,v)
if __name__=='__main__':compute()
