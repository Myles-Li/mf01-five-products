from local_syz import *
def top_data(D,cut,p=103):
    F=reduce_system(max(11,11+D-cut))
    B=sorted(mons(D,W),key=lambda m:-weight(m,W))
    src=[m for m in B if odd(m) and weight(m,W)>=cut]
    ix={v:i for i,v in enumerate(src)}
    dst=sorted([(i,m) for i in range(5) for m in B if odd(m)!=eps[i] and cut<=weight(m,W)+d[i]<=D], key=lambda im:-weight(im[1],W)-d[im[0]])
    terms=[[(m,v,weight(m,W)) for m,v in h.to_dict().items() if weight(m,W)<=D-cut+di] for h,di in zip(F,d)]
    return src,ix,dst,terms
def top_rank(D,cut,p=103):
    src,ix,dst,terms=top_data(D,cut,p)
    path='tmp/rawtop.txt'
    with open(path,'w') as out:
        print(p,len(src),len(dst),file=out)
        for i,m in dst:
            z=weight(m,W)
            row=[(ix[tuple(a+b for a,b in zip(m,t))],int(v.p)*pow(int(v.q),-1,p)%p)for t,v,k in terms[i] if z+k<=D]
            print(len(row),' '.join('%d %d'%q for q in row),file=out)
    s=subprocess.check_output(['tmp/localtrial.exe',path],text=True).splitlines()
    return len(src),len(dst),int(s[0].split()[1])
if __name__=='__main__':
    L=syz_matrix(28)
    for k in range(28,22,-1):
        A,B,r=top_rank(28,k)
        eligible=sum(d[i]+weight(m,W)>=k for i,m in L)
        print(k,A,B,r,eligible,eligible-r,flush=True)
