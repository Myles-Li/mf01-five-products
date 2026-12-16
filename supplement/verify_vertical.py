"""Exact checks for the exclusion of vertical curves at (12,14).
Run with Python -B after compiling border_rank.cpp /DALL_DEGREES to tmp/extended.exe.
"""
import sys
from itertools import product
from math import comb
from flint import fmpq_mat,fmpq_mpoly_ctx,fmpq
from centered_system import coeffs
from even_limit12 import inputs,minors,det
from small_angular import W,leading,equations,local,weight
from angular12 import angular,rank
if not __debug__:raise RuntimeError('enable assertions')

def even():
    T,M,H,d=inputs();a,b,c,h=T.gens();z=a*0;one=z+1
    A=d[9,6]
    assert A==52*(2300*h**3+575*h**2+36*h+1)/23
    assert A.gcd(d[9,4]*d[11,6])==1
    minors4=list(minors([row[:4]for row in M]))
    K=z
    for f in minors4:K=K.gcd(H.resultant(f,2))
    assert K==a**3*(a*a-4*b)**12
    m5=det([row[:5]for row in M])
    for x,y in [(z,one),(one,one/4)]:
        v=(x,y,c,h)
        assert H.compose(*v).gcd(m5.compose(*v))==c
    K=715-4004*b+6160*b*b-2240*b**3
    assert H.compose(one,b,z,h)==-(1-4*b)*K/32768
    assert H.compose(z,z,c,h)==-c**3/8
    assert K.gcd(m5.compose(one,b,z,h))==1
    N=[row[:3]+[row[3]*b*d[9,4]+row[4]*c*d[11,6]]for row in M]
    L=H.resultant(m5,2).gcd(H.resultant(A.resultant(next(minors(N)),3),2))
    assert L==a**6*(a*a-4*b)**18
    R=A*d[11,4]-d[11,6]*d[9,4]
    J=A*d[11,2]-d[11,6]*d[9,2]
    V=A*d[13,4]-d[13,6]*d[9,4]
    N=det([row[:4]+[row[4]*a*J+row[5]*b*V]for row in M]).compose(one,b,z,h)
    assert K.resultant(N,1).gcd(R)==h**3
    print('ordinary even directions checked',flush=True)
def large():
    T=fmpq_mpoly_ctx.get(('z','t'));z,t=T.gens()
    A=coeffs(12,14,25)
    P=[1+z*0]+[(26*A[j]*z+(25*t-26*A[1]*z)*A[j-1])*z**(j-1)/(26-j) for j in range(1,16)]
    H=[P[0]]
    for j in range(1,16):H.append((P[j]-sum(H[i]*H[j-i] for i in range(1,j)))/2)
    assert H[14].gcd(H[15])==z+t/2
    print('large square residual gcd checked',flush=True)
def jet(f,k,w=(1,1,1,1)):
    return f.context().from_dict({m:c for m,c in f.to_dict().items()if weight(m,w)==k})
def jet_dim(H,base,k,parity=False):
    T=H[0].context();x=T.gens()
    U=[x[i]+base[i] if base[i]==0 else x[i]*0+base[i] for i in range(4)]
    if base[0]==1:U[2]+=x[2]
    omit=0 if base[0] else 2
    W=[f.compose(*U) for f in H]
    V=[m for m in product(range(k+1),repeat=4) if not m[omit] and sum(m)<=k]
    out=[]
    for e in range(2 if parity else 1):
        ix={m:j for j,m in enumerate(m for m in V if not parity or sum(m)%2==e)}
        labels=[]
        for f in W:
            F={m:c for m,c in f.to_dict().items()if sum(m)<=k}
            if F:labels.extend((m,F)for m in V if sum(m)+min(map(sum,F))<=k)
        A=fmpq_mat(len(labels),len(ix))
        for j,(m,F) in enumerate(labels):
            for n,c in F.items():
                a=tuple(x+y for x,y in zip(n,m))
                if a in ix:A[j,ix[a]]=c
        out.append(len(ix)-A.rank())
    return out
def exceptional(H):
    # In the chart with the weight-two variable equal to 1 solve the first
    # equation, then check the orders 3 and 5 of the second.
    z,u,a,v=H[0].context().gens();o=z*0;i=o+1
    A,B=[f.compose(z,u,i,v)for f in H[:2]]
    s=jet(A,1).derivative(3)
    assert s.is_constant() and s and jet(A,1)==s*v
    def plug(f,t):
        return sum(c*z**m[0]*u**m[1]*t**m[3]for m,c in f.to_dict().items()if sum(m)<=5)
    t=o
    for k in range(1,6):t-=jet(plug(A,t),k)/s
    F=plug(B,t)
    D=z**3+36*z*z*u+575*z*u**2+2300*u**3
    assert min(map(sum,F.monoms()))==3 and jet(F,3)%D==0
    assert jet(F,5).gcd(D)==1
    assert jet(t,3)%D==0
    print('chart at the weight-two axis: cubic and quintic checked',flush=True)
def quartic():
    H=angular(cache=False)
    assert jet_dim(H,(0,0,1,0),6,True)==[8,7]
    assert jet_dim(H,(1,0,-16,0),5)==[8]
    exceptional(H)
    a=H[0].context().gens()[2]
    d=(5,9,13,30)
    assert rank(H,d,W,46,p=103)[-2:]==[15,16]
    assert rank(H,d,W,46,p=103,extra=(2,a))[-6:]==[0]*6
    print('quartic initial ideal checked',flush=True)
def small():
    w,H,g=local(10)
    R=H[0].context()
    t=R.gens()[1];A,B,C,F,V,X,Y,Z=R.gens()[-8:]
    assert H[0]==A*t*(4*t*A*C-3*t*B**2-20*A*X+10*B*F)/6400
    assert jet(g,3,w)==2*t*A/5
    T,p,G=leading()
    z,u,l,t=T.gens()
    L=-14*z**2-28*z*u-182*u**2
    U=336*z*u**2+1456*u**3
    assert all(not f.compose(z,u,L,U) for f in G.values())
    g=G[19]
    assert (g.derivative(2)-26*g.derivative(3)).compose(z,u,L,U).subs({'z':0,'u':1})==14**13
    assert (fmpq(105,384)+fmpq(15,384))/2==fmpq(5,32)
    H=equations()
    assert jet_dim(H,(0,0,1,0),6,True)==[8,7]
    exceptional(H)
    from tail_lift import chart
    J,w=chart(12,False,19,True,True,0,1)
    x,y,v=J[0].context().gens()
    J[2]-=(3-2*y)*J[1]/8
    for f,k,b,g in zip(J,(15,17,19),(1,1,-2),H):
        assert jet(f,k,w)*b==g.compose(x,x/32,y,v)
    d=(15,17,19,58)
    for p in ([79,109]if '--twice' in sys.argv else [79]):
        assert rank(H,d,W,85,p=p)[-2:]==[324,324]
        assert rank(H,d,W,85,p=p,extra=(2,l))[-6:]==[2]*6
    print('small square initial ideal and independent first-three-form check passed',flush=True)
if __name__=='__main__':
    even();large();small();quartic()
