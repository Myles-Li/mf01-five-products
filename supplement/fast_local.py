from sixlocal import *
from local14 import mons
import subprocess
def raw(F,w,par,D,p=103):
    def odd(t):return weight(t,par)%2
    allm=sorted(mons(D,w),key=lambda t:(-weight(t,w),t[::-1]))
    cols=[m for m in allm if odd(m)]
    idx={m:i for i,m in enumerate(cols)}
    shifts=[]
    for f in F:
        vals=[(m,weight(m,w),int(v.p)*pow(int(v.q),-1,p)%p) for m,v in f.to_dict().items()]
        low=min(y for x,y,v in vals)
        for k in allm:
            d=weight(k,w)
            if d+low<=D and odd(k)!=odd(vals[0][0]):shifts.append((d+low,d,k,vals))
    shifts.sort(key=lambda h:h[0],reverse=True)
    path='tmp/localtrial.txt'
    with open(path,'w',encoding='ascii') as fp:
        print(p,len(cols),len(shifts),file=fp)
        for d1,d,k,vals in shifts:
            row=[(idx[tuple(x+y for x,y in zip(k,m))],v) for m,r,v in vals if r+d<=D]
            print(len(row),' '.join('%d %d'%pair for pair in row),file=fp)
    lines=subprocess.check_output(['tmp/localtrial.exe',path],text=True).splitlines()
    B=[cols[int(j)] for j in lines[1].split()]
    print(lines[0],len(B),[sum(weight(m,w)==i for m in B) for i in range(D+1)],flush=True)
    return B
def finite13(D,p=103):
    return raw(list(data().values()),(1,2,2,3,3,9),(0,0,1,0,1,1),D,p)
if __name__=='__main__':finite13(30)
