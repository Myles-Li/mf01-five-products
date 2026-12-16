"""Auxiliary certificate search on the homogeneous Lambda=0 chart."""
from cert176 import *
def make_goals():
    ee,args,ct,cu,matrix,gate,make=prepare(True)
    items=[(0,j)for j in range(1,7)]+[(1,1),(1,2),(2,1),(2,2)]
    with (base/'target176.txt').open('w')as f:
        print(len(items),file=f)
        for ip,jp in items:
            wt=5*ip+6*jp
            v=make(ee**ip*g**jp)[0]
            data=[]
            for k,p in enumerate(v):
                for m,x in p.to_dict().items():
                    Z,A,B,C,D,E,G=m
                    assert not C and not E and not G
                    if Z+A+2*B+4*D+weights[k]==wt:data.append((A,B,D,k,int(x)))
            print(wt,len(data),file=f)
            for row in data:print(*row,file=f)
if __name__=='__main__':make_goals()
