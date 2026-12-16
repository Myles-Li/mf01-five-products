"""Additional necessary columns for the ordinary quadratic chart."""
from export176 import *
from cut176 import *
from primitive176 import primitive
wextra=(23,25,37)
def more(level=1):
    ee,args,ct,cu,matrix,gate,make=prepare(True,level)
    for x,w in zip(primitive(),wextra):
        assert degree(x)==w
        yield make(x.compose(z,a,b,c,d,ee,g))
def vectors(level=1):
    yield from raw(60,level)
    for w,bk in zip(wextra,more(level)):
        for j,col in enumerate(bk):yield w+weights[j],col
def export(path,depth=70):
    with path.open('w')as f:
        print(depth,9,90,file=f)
        print(*weights,file=f)
        for w,vec in vectors():
            print(w,sum(map(len,vec)),file=f)
            for k,x in enumerate(vec):
                for m,v in x.to_dict().items():
                    assert m[3]==m[5]==m[6]==0
                    r=w-weights[k]-m[0]-m[1]-2*m[2]-4*m[4]
                    assert r>=0 and r%5==0
                    print(k,m[1],m[2],m[4],r//5,int(v),file=f)
if __name__=='__main__':export(here/'global176.txt')
