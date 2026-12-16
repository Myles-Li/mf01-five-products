"""High equations at fixed polynomial cost. p_i denote descending coefficients.
Affine positions -1,+1. Homogenizing variable is the half-length Z.
"""
from centered_system import coeffs,W6
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
from local14 import weight
import os,subprocess
ctx.threads=1
def inputs(a,b,skip=(),p=0):
    n=33-a-b
    w=tuple(i for i in range(1,n+1) if i not in skip)
    names=tuple('p'+str(i) for i in w)
    R=nmod_mpoly_ctx.get(names,p) if p else fmpq_mpoly_ctx.get(names)
    q=[R.constant(1)]
    P=q[:]
    cf=coeffs(a,b,31)
    for i in range(1,32):
        y=sum(q[j]*cf[i-j] for j in range(min(i,n+1)))
        if i<=n:
            v=R.constant(0) if i in skip else R.gens()[w.index(i)]
            q.append(v*(32-i)/32-y)
        else:v=y*32/(32-i)
        P.append(v)
    return R,w,P
def forms(P):
    def root(X,d):
        S=[X[0]]
        for i in range(1,d+1):
            S.append((X[i]-sum(S[j]*S[i-j] for j in range(1,i)))/2)
        return S
    S=root(P,16)
    B=root(S,8)
    def sq(X,j):
        return sum(X[k]*X[j-k] for k in range(max(0,j+1-len(X)),min(j+1,len(X))))
    G={j:sq(S,j)-P[j] for j in range(17,30)}
    J={j:sq(B,j)-S[j] for j in range(9,14)}
    L=[]
    for i in range(4):L.append(G[i+20]-sum(L[j]*B[i-j] for j in range(i)))
    E={i:G[i]-sum(L[j]*B[i-20-j] for j in range(max(0,i-28),4)) for i in range(24,30)}
    c=B[1]/2
    def pi(h,k):
        y=[h[k+i]-h[k]*B[i] for i in range(6)]
        return [y[2],y[3],y[5]-c*y[4]]
    j=[J[10],J[11],J[13]-c*J[12]]
    e=pi(E,24)
    l=pi({i:sq(L,i) for i in range(6)},0)
    F={9:J[9],17:G[17],18:G[18],19:G[19],21:L[1]-c*L[0],25:E[25]-B[1]*E[24]}
    return F,L,j,e,l
def zero(P):
    F,L,*_=forms(P)
    return {**F,20:L[0],22:L[2],23:L[3]}
def write(path,F,w,p=79,h=1):
    with open(path,'w',encoding='ascii') as out:
        print(p,len(F),file=out)
        for k,f in F.items():
            d=f.to_dict()
            print(k,len(d),file=out)
            for t,v in d.items():
                assert weight(t,w)<=k and (k-weight(t,w))%h==0
                c=int(v.p)*pow(int(v.q),-1,p)%p
                print(*t,c,file=out)
def run(path,w,D,h=1,exe='cenrank'):
    env='tmp/'+exe+'.exe'
    return subprocess.check_output([env,path,str(len(w)),str(D),str(h),''.join(map(str,w))],text=True)
def test(a,b,D,h=1):
    R,w,P=inputs(a,b,(1,))
    F=zero(P)
    path=f'tmp/lzero{a}-{b}.txt'
    write(path,F,w,h=h)
    return run(path,w,D,h)
if __name__=='__main__':
    print(test(12,14,75))
