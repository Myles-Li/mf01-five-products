"""Check the 1946 bound for k=1. Construction adapted from agent_cross/q4/MATRIX.md."""
from pathlib import Path
import sys,os,subprocess
from math import comb
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,write13,nmod_mpoly_ctx,prod,conv,root
if not __debug__:raise RuntimeError("enable assertions")

def sections():
    S,F,*_=data_gen(1)
    z,a,b,c,d,e,g=S.gens()
    I=z**0;O=0*z
    def sq(D):return prod(D,D,2*len(D)-2)
    def calc(Q):
        assert Q[1]==2*I and Q[2]==3*I
        return F[9].compose(I,*Q[1:],O)
    A=3*I/2;B=(3*I+2*A-A*A)/2
    q1=prod([I,-I],sq([I,A,B]),5)
    q2=sq([I,I,I])+[O]
    q3=prod(sq([I,3*I/2]),[I,-I,15*I/4],4)+[O]
    assert [calc(q) for q in [q1,q2,q3]]==[9,5,1]
    Qd=prod(sq([I,-I]),sq([I,2*I]),4)+[O]
    assert Qd[1]==2*I and Qd[2]-3*I==7*I
    P=sq([I,O,O,I])
    assert -2*root(root(P,9),9)[9]==8
    P=prod(sq([I,a,I/2]),[I,O,-I],6)
    f=-2*root(root(P,9),9)[9]
    assert not f%a and (f//a).subs({1:0})==11
    assert F[18].subs({0:0,1:0,2:0,3:0,5:0})==6*d**3*g+8*g**3
    assert all(F[18](0,0,0,0,1,0,i)==0 for i in [0,3,10])
    jac=[[int(F[k].derivative(i)(0,0,0,0,1,0,0))for i in (5,6,3)]for k in (9,18,19)]
    assert jac==[[2,0,0],[0,6,0],[0,0,11]]
    print('Finite and infinite sections OK')

def jets():
    S=nmod_mpoly_ctx.get(('p','z','T'),13)
    p,z,t=S.gens();I=p**0;O=0*p
    def cut(f,lo=0,hi=12):
        return S.from_dict({m:v for m,v in f.to_dict().items()if lo<=m[0]+m[1]<hi})
    def rt(X,n):
        H=[I]
        for i in range(1,n+1):
            H.append(cut((X[i]-conv(H,H,i))/2))
        return H
    def val(c,e,g):
        Q=[I,p+2*z,t*p**2+3*z**2,c,I,e]
        P=prod([comb(15,i)*(-z)**i for i in range(16)],Q,25)
        P[6]+=g
        P[19]-=2*g*z**13
        H=rt(P,16);B=rt(H,8)
        G=[cut(conv(H,H,j)-P[j]) for j in range(17,26)]
        L=[]
        for i in range(4):
            L.append(cut(G[3+i]-conv(L,B,i)))
        e8=cut(G[7]-conv(L,B,4))
        e7=cut(G[8]-conv(L,B,5))
        return {9:cut(conv(B,B,9)-H[9]),17:G[0],18:G[1],19:G[2],
                21:cut(L[1]-B[1]*L[0]/2),25:cut(e7-B[1]*e8)}
    c=e=g=O
    for i in range(1,12):
        v=val(c,e,g)
        c-=cut(v[19],i,i+1)/11
        e-=cut(v[9],i,i+1)/2
        g-=cut(v[18],i,i+1)/6
    v=val(c,e,g)
    assert not any(v[k]for k in (9,18,19))
    h=z*z*(p+6*z)
    f=5*p*h*(p*t+4*p+11*z)
    assert not cut(v[17]-f,0,9)
    for a in [v[21]-9*v[17],v[25]-6*v[17]]:
        assert not cut(a,0,9)
        assert a and not a%h
        assert all(m[0]+m[1]==9 for m in a.monoms())
    print('Truncated local relations OK')

def systems():
    _,F,*_=data_gen(1)
    for name,variables,w,hi in [('slice','zpceg',(1,1,3,5,6),52),
                                ('rel','zcdeg',(1,3,4,5,6),75),
                                ('special','zpcdeg',(1,1,3,4,5,6),75)]:
        U=nmod_mpoly_ctx.get(tuple(variables),13)
        r=dict(zip(variables,U.gens(),strict=True))
        z=r['z'];p=r.get('p',0*z)
        d=r.get('d',p**4)
        vec=[f.compose(z,p+2*z,p**2+3*z**2,r['c'],d,r['e'],r['g'])for f in F.values()]
        yield name,vec,w,hi

def ranks(run):
    res={}
    for name,vec,w,hi in systems():
        path=here/('cp_'+name+'.txt')
        log=here/('cp_'+name+'.log')
        old=path.read_bytes()if path.exists()else None
        write13(str(path),vec,w)
        if old is not None:assert old==path.read_bytes()
        if run:
            cmd=[str(here.parent/'tmp'/'frobrank.exe'),str(path),str(len(w)-1),str(hi),'1',''.join(map(str,w[1:]))]
            out=subprocess.check_output(cmd,text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
            log.write_text(out,encoding='ascii')
        lines=log.read_text(encoding='ascii').splitlines()
        h={int(x.split()[0]):int(x.split()[2])for x in lines if 'dim_bound'in x}
        res[name]=[h[k]for k in range(hi+1)]
    v=res['slice']
    assert sum(v)==9005 and v[-6:]==[0]*6
    Y=res['rel'];H=res['special']
    assert H[75]==427 and sum(Y)==2373
    assert Y[45:]==([3,4,3,5]*8)[:31]
    cols=[];rows=[]
    for s in range(76):
        cols.extend([s]*Y[s])
        count=len(cols)-H[s]-len(rows)
        assert count>=0
        rows.extend([s]*count)
    r=len(rows)
    assert (r,sum(rows),sum(cols[:r]))==(1946,115219,50974)
    print('row counts', [rows.count(w)for w in range(45,76)])
    print('order',r,'degree at most',(sum(rows)-sum(cols[:r]))//2)

if __name__=='__main__':
    sections();jets();ranks(sys.argv[1:]==['run'])
