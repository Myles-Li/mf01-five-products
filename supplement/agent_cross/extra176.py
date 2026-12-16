"""Select low-weight primitive extra consequences for saturation."""
from export176 import *
from cut176 import *
from ordinary27_columns import cases
from project176 import mons
from flint import nmod_mat

def extras():
    old=cases(2,'quad_high')
    D=[sum(((i-2*(n-i))*W[i]*h[n-i]for i in range(max(0,n-16),min(n+1,9))),nil) for n in range(25)]
    def clean(x):
        if not x:return x
        for k in (z,e,g):
            while not x%k:x=x//k
        return x
    extra=[clean(g*z*z*fn[i]-D[19+i]*delta)for i in range(6)]
    return old[7:]+[i for i in extra if i]
def pick():
    ee,args,ct,cu,matrix,gate,make=prepare(True)
    cur=[(w,b)for w,b in zip(blocks,matrix())if w<=25]
    src=extras()
    chosen=[]
    for k in range(19,26):
        batch=[(i,u)for i,u in enumerate(src)if degree(u)==k]
        if not batch:continue
        ix={(j,m):o for o,(j,m) in enumerate((j,m)for j,v in enumerate(weights)for m in mons((1,1,2,4,5),k-v))}
        def line(vec,shift):
            result=[0]*len(ix)
            for j,v in enumerate(vec):
                for m,a in v.to_dict().items():
                    q=(shift[0]+m[0],shift[1]+m[1],shift[2]+m[2],shift[3]+m[4])
                    r=k-weights[j]-q[0]-q[1]-2*q[2]-4*q[3]
                    assert r>=0 and r%5==0
                    result[ix[j,q+(r//5,)]]=int(a)
            return result
        vecs=[line(v,m)for w,bb in cur for j,v in enumerate(bb)for m in mons((1,1,2,4,5),k-w-weights[j])]
        rk=nmod_mat(vecs,13).rank()
        for i,x in batch:
            bb=make(x.compose(z,a,b,c,d,ee,g))
            v=line(bb[0],(0,0,0,0,0))
            r=nmod_mat(vecs+[v],13).rank()
            if r>rk:
                rk=r;cur.append((k,bb));vecs.append(v);chosen.append((i,k))
        print('choices',chosen,flush=True)
if __name__=='__main__':pick()
