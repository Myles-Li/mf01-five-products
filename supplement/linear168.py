"""A universal low-degree system for degree <=1 final quotient at d*g != 0.
All series are in descending degree. Characteristic 13.
"""
from flint import nmod_mpoly_ctx,ctx
from frob13 import write13
from verify_ordinary27_zero import prod,conv,root
ctx.threads=1
if not __debug__:raise RuntimeError('keep assertions')
weights=(1,2,3,4,4,5,13)
def system():
    R=nmod_mpoly_ctx.get(tuple('abcdrfu'),13)
    a,b,c,d,r,f,u=R.gens()
    I=a**0;O=0*a
    # r=G_9/gamma, m=G_8/gamma, l=G_7/gamma
    m=2*f-5*r*a/2
    l=(b/2-3*a*a/8)*r+a*m/2
    h6=(7*r*b+4*m*a+l)/6
    h=[I,a,b,c,d,f,h6,O]
    G=[O,O,O,O,r,m,l]
    C=[2*(3-i)*h[i]+sum(((7+2*i-3*j)*G[j]*h[i-j]for j in range(4,i+1)),O)for i in range(7)]
    assert C[5]==C[6]==0
    def missing(h):
        W=prod(h,h,7)
        V=[I]
        for _ in range(5):V=prod(V,W,7)
        return conv(V,C[:5],7)
    h[7]=-missing(h)/8
    assert not missing(h)
    W=prod(h,h,7)
    v=W[7]
    base=W+[O]*5+[-u*q for q in W]+[O]*12
    S=root(base,16);B=root(S,8)
    assert S[:8]==h
    G0=[conv(S,S,i)-base[i]for i in range(26)]
    gamma=-G0[19]
    F={9:conv(B,B,9)-S[9],17:G0[17],18:G0[18],20:G0[20],21:G0[21],22:G0[22],
       23:G0[23]-gamma*r,24:G0[24]-gamma*m,25:G0[25]-gamma*l}
    assert all(g.degrees()[6]<=1 for g in list(F.values())+[gamma])
    return R,W,S,C,gamma,F
if __name__=='__main__':
    R,W,S,C,gam,F=system()
    print('v',W[7],flush=True)
    for i,g in F.items():print(i,len(g),g.degrees(),flush=True)
    write13('tmp/unitlin168.in',list(F.values()),weights)

def lower_input(linear=True):
    R,W,S,C,g,F=system()
    T=nmod_mpoly_ctx.get(tuple('abcdrfvug'),13)
    G=T.gens()
    def lift(p):return p.compose(*G[:6],G[7])
    polys=[G[6]-lift(W[7]),G[8]-lift(g)]+list(map(lift,F.values()))
    if not linear:polys.append(G[4])
    path='tmp/lin168_'+str(int(linear))+'.txt'
    write13(path,polys,(1,2,3,4,4,5,7,13,19))
    return path

def run(order,D,linear=True,exe='tmp/uvg168.exe'):
    import subprocess
    path=lower_input(linear)
    res=subprocess.run([exe,path,'8',str(D),'1','234457dj',str(len(order)),'uv:'+order],
                       text=True,capture_output=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    print(res.returncode,res.stderr[:220],flush=True)
    for line in res.stdout.splitlines():
        if line.startswith(('pass','unit','variable','weight',str(D)+' ')):print(line,flush=True)
    return res
