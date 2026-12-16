"""Independent endpoint test for a=1, b=2+s. Input assumes all-column identities."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as Poly,ctx
from pathlib import Path
from hashlib import sha256
import sys
ctx.threads=1
base=Path(__file__).resolve().parents[1]/'tmp'/'nonpar'
s=Poly([0,1],13);I=s**0;O=s*0
def raw(path):
    data=Path(path).read_bytes()
    print('file',Path(path).name,'SHA256',sha256(data).hexdigest(),flush=True)
    width=len(data)//14
    assert width>0 and width*14==len(data)and max(data)<13
    D,_,*F=[Poly(list(data[i:i+width]),13)for i in range(0,len(data),width)]
    H,C=F[:6],F[6:]
    assert len(C)==6 and D.degree()>0 and int(D.leading_coefficient())==1 and D[0] and all(H)
    print('D,H,C degrees',[f.degree()for f in [D]+F])
    return D,H,C
def separate(D,H,B):
    # Record every linear factor where any denominator vanishes, with its full D multiplicity.
    exc=I;m=D;bad={}
    for b in range(13):
        r=(b-B)%13
        if not D(r) and not all(x(r)for x in H):
            p=s-r;t=0
            while not m(r):
                n,z=divmod(m,p)
                assert not z and n*p==m
                exc*=p; m=n;t+=1
            bad[b]=t
    assert exc*m==D and exc.gcd(m)==I
    print('denominator roots b and multiplicities',bad,'regular degree',m.degree(),flush=True)
    for x in H:
        q=x.gcd(m)
        assert q==I,('denominator roots outside prime field',q.degree())
    return m,bad

def frob(x,m):
    a=x.coeffs()
    t=[0]*(13*len(a))
    t[::13]=a
    return Poly(t,13)%m
def scale(m,H,C,B):
    # Avoid rational inversion. Give variables their original weights.
    weights=(3,4,5,6,7,13)
    h0=I
    for h in H:h0=h0*h
    assert h0.gcd(m)==I
    a=h0%m
    out=[a,(s+B)*a*a%m]
    for h,c,k in zip(H,C,weights):
        w,rem=divmod(h0,h)
        assert not rem and w*h==h0
        p=(w*c*pow(a,k-1,m))%m
        assert (h*p-c*pow(a,k,m))%m==0
        out.append(p)
    return out
def power_end(m,x):
    a,b,c,d,f,h,v,u=x
    def coeff(A,B,i):
        return sum((A[j]*B[i-j]for j in range(max(0,i+1-len(B)),min(i+1,len(A)))),O)%m
    def multiply(A,B):
        return [coeff(A,B,i)for i in range(min(17,len(A)+len(B)-1))]
    T=[I,a,b,c,d,f,h]
    W=multiply(T,T)[:7]+[v]
    W2=multiply(W,W)
    W4=multiply(W2,W2)
    W7=multiply(multiply(W4,W2),W)
    # P^7 = W^7(1-7u*y^13) modulo y^17. The correction from P^13 is -a^13*y^13.
    correction=(7*u+frob(a,m))%m
    S=W7[:13]+[(W7[i]-correction*W7[i-13])%m for i in range(13,17)]
    assert S[:7]==T
    assert multiply(S,S)==W+[O]*5+[(-u*w)%m for w in W[:4]]
    gamma=(-u*W[6]-coeff(S,S,19))%m
    right=O
    for w in W:right=(right*u+frob(w,m))%m
    right=right*pow(u,12,m)%m
    return gamma,(frob(gamma,m)-right)%m

def prime_endpoint(b,x):
    # u=d0^13 in F13 implies d0=u in every residue extension.
    c,d,f,h,v,u=x
    H=Poly([1,1,b,c,d,f,h],13)
    W=H**2%s**7+v*s**7
    P=(I-u*s**13)*W
    S=P**7*(I-s**13)%s**17
    assert (S*S-P)%s**17==0 and S%s**7==H
    g=int((P-S*S)[19])
    A=Poly([int(W[i])for i in range(7,-1,-1)],13)
    return g,(g-pow(u,12,13)*int(A(u)))%13
def prime(path):
    out=set()
    lines=Path(path).read_text(encoding='utf-8-sig').splitlines()
    assert len(lines)==13
    for b,line in enumerate(lines):
        x,rank,tag,*tail=line.split()
        assert int(x)==b and 0<=int(rank)<=1995
        if tag=='excluded':
            assert not tail
            continue
        assert tag=='candidates' and len(tail)==6
        z=list(map(int,tail))
        assert all(-1<=k<=12 for k in z)
        if not all(z[-2:]):continue
        if min(z)>=0:
            g,res=prime_endpoint(b,z)
            print('b',b,'gamma',g,'direct gamma-u^12 A(u)',res)
            if not g or res:continue
        out.add(b)
    print('special charts required',sorted(out))
    assert out=={4,10}
    return set(range(13))-out
def audit(path,meta,plog):
    header=list(map(int,Path(meta).read_text().splitlines()[0].split()))
    assert header==[1995,3026,7,2,166]
    B=header[3]
    D,H,C=raw(path)
    m,bad=separate(D,H,B)
    if m.degree()>0:
        X=scale(m,H,C,B)
        g,z=power_end(m,X)
        p=m.gcd(z)
        print('endpoint gcd degree',p.degree(),'gamma vanishes modulo gcd',not g%p)
        assert not g%p
    excluded=prime(plog)
    left=sorted(set(bad)-excluded)
    print('exceptional b requiring separate proof',left)
    print('Conditional endpoint verification only. Requires the seven all-column identities.')
if __name__=='__main__':
    if not 2<=len(sys.argv)<=4:
        raise SystemExit('audit_terminal168.py COEFF [PRIME_LOG] [SCALAR_META]')
    path=sys.argv[1]
    plog=sys.argv[2] if len(sys.argv)>2 else Path(__file__).with_name('audit_prime168.log')
    meta=sys.argv[3] if len(sys.argv)>3 else base/'scalar.meta'
    audit(path,meta,plog)
