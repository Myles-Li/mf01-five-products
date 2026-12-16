"""Local expansion at (x^2-1)^16, in the centred (12,14) family."""
from last_local import middle
from lastgate import forms
from local14 import weight,mons
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
W=(1,2,2,3,4)
def source():
    F=middle(12,selector=lambda P:forms(P)[0])
    R=F[9].context()
    A,B,E,C,V,g=R.gens()
    return {i:h.compose(A,B,E,C,V-C,g) for i,h in F.items()}
def low(f):
    return min(weight(m,W+(10,)) for m in f.monoms()) if f else 999
def reduced(D=15):
    F=source()
    R=F[9].context()
    A,B,E,C,V,g=R.gens()
    G=F[19]+7*F[17]
    J=G.derivative(5)(*[0]*6)
    assert J and low(G)==10
    T=fmpq_mpoly_ctx.get(('a','b','e','c','v'))
    def tr(h,k):
        if not h:return h
        return T.from_dict({m:c for m,c in h.to_dict().items() if weight(m,W)<=k})
    def coeffs(h):
        return [T.from_dict({m[:-1]:c for m,c in h.to_dict().items() if m[-1]==j and weight(m,W+(10,))<=D}) for j in range(D//10+1)]
    def value(F,t):
        y=T.constant(0)
        for j in range(len(F)-1,-1,-1):
            if y:y=tr(y*tr(t,D-10*j-low(y)),D-10*j)
            y+=F[j]
        return y
    t=T.constant(0)
    H=coeffs(g-G/J)
    for _ in range(D):
        t1=value(H,t)
        if t1==t:break
        t=t1
    assert low(t)>=10 and not value(coeffs(G),t)
    H=[F[9],F[18],F[17],F[21]-21*F[17],F[25]-105*F[17]+35*A*F[17]/2]
    H[4]-=80*H[3]/63
    return [value(coeffs(q),t) for q in H]
def pilot(D=31,p=103):
    import subprocess
    F=reduced(D)
    print('forms',[(low(h),len(h))for h in F],flush=True)
    B=sorted(mons(D,W),key=lambda t:(-weight(t,W),t[::-1]))
    ix={m:i for i,m in enumerate(B)}
    rows=[]
    for h in F:
        terms=sorted((weight(m,W),m,int(c.p)*pow(int(c.q),-1,p)%p)for m,c in h.to_dict().items())
        d=low(h)
        for m in mons(D-d,W):
            k=weight(m,W)
            rows.append((k+d,k,m,terms))
    rows.sort(key=lambda r:-r[0])
    path='tmp/finite12pilot.txt'
    with open(path,'w') as f:
        print(p,len(B),len(rows),file=f)
        for _,k,m,terms in rows:
            data=[]
            for j,t,v in terms:
                if j+k>D:break
                data.append((ix[tuple(a+b for a,b in zip(t,m))],v))
            print(len(data),' '.join('%d %d'%x for x in data),file=f)
    s=subprocess.check_output(['tmp/localtrial.exe',path],text=True).splitlines()
    print(s[0],len(rows))
    hist=[0]*(D+1)
    for x in s[1].split():hist[weight(B[int(x)],W)]+=1
    print(sum(hist),hist,flush=True)
if __name__=='__main__':pilot()

def jet(D,order=(4,3,2,1,0),p=103,extra=(),F=None,cap=5,name='jet12'):
    import subprocess
    if F is None:F=reduced(11+cap)
    path='tmp/'+name+'.txt'
    with open(path,'w') as f:
        print(p,len(order),len(F)+len(extra),file=f)
        print(*(W[i]for i in order),file=f)
        for h in [*F,*extra]:
            k=low(h)
            terms=[(m,c) for m,c in h.to_dict().items() if weight(m,W)<=k+cap]
            print(len(terms),file=f)
            for m,c in terms:print(*(m[i]for i in order),int(c.p)*pow(int(c.q),-1,p)%p,file=f)
    s=subprocess.check_output(['tmp/jet.exe',path,str(D)],text=True)
    print(s,flush=True)
    return s
