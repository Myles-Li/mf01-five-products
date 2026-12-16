"""Generate inputs for the optional weighted-layer certificate search."""
from cert176 import *
def export_rows(piv,depth,name):
    count=sum(int(w+q<=depth)for w in blocks for q in weights)
    with (base/name).open('w') as f:
        print(depth,len(piv),count,file=f)
        print(*(weights[i]for i in piv),file=f)
        for w,vec in raw(depth):
            print(w,sum(len(vec[i])for i in piv),file=f)
            for k,i in enumerate(piv):
                for m,a in vec[i].to_dict().items():
                    assert m[3]==m[5]==m[6]==0
                    r=w-weights[i]-m[0]-m[1]-2*m[2]-4*m[4]
                    assert r>=0 and r%5==0
                    print(k,m[1],m[2],m[4],r//5,int(a),file=f)
if __name__=='__main__':
    export_rows(hidden,53,'proj7.txt')
    export_rows(list(range(9)),60,'proj9.txt')
