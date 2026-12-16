"""Recover an approximation to a five-gate circuit with endpoint orders 12 and 13.
Not needed for verification. Output: the rational centre used by the proof.
"""
from math import comb
from pathlib import Path
from flint import arb,arb_poly as Poly,arb_mat,ctx
ctx.prec=640
ctx.threads=1
x=Poly([0,1])
one=x**0
seed=['-5.136723489172908','9.06884081744651','-13.006861087882031',
      '-0.9992245325580235','6.1711028640081365','-16.71061218248671',
      '51.03357887577359','-17.086414286022205','11.50008599922773']

def rootpart(P,n):
    s=[arb(1)]
    for i in range(1,n+1):
        s.append((P[2*n-i]-sum(s[j]*s[i-j] for j in range(1,i)))/2)
    return Poly(s[::-1])

def initial():
    a,b,c,d,e,f,g,h,w=map(arb,seed)
    u=x*x-1
    H=(25*u**12).integral()
    P=u**16+(a+d*x)*u**15+(b+e*x)*u**14+(c+f*x)*u**13+g*H+h*(x-1)*u**12
    S=rootpart(P,16)
    B=rootpart(S,8)
    J=B*B-S
    G=S*S-P
    C=x**4+B[7]/2*x**3
    gam=B[7]/2
    y0=J[6]; y1=B[6]-gam**2
    z0=J[5]-gam*y0;z1=B[5]-gam*y1
    q0=2*y0*z0-gam*y0*y0
    q1=2*(y0*z1+y1*z0)-2*gam*y0*y1-4*(J[3]-gam*J[4]+gam**2*z0)
    q2=2*y1*z1-gam*y1*y1-4*(B[3]-gam*B[4]+gam**2*z1)
    roots=[(-q1+i*(q1*q1-4*q0*q2).sqrt())/(2*q2) for i in (1,-1)]
    r=next(v for v in roots if v>0).sqrt()
    y=(y0+y1*r*r)/(2*r)
    z=(z0+z1*r*r)/(2*r)
    D=r*C+y*x*x+z*x
    V=S-B*B+D*D-r*r*B
    k=w.sqrt()
    rem=G
    ll={}
    for j in range(4,0,-1):
        ll[j]=rem[8+j]
        rem=rem-B*ll[j]*x**j
    t,l,m=[ll[j]/(2*k) for j in (4,2,1)]
    D5=k*B+t*C+l*x*x+m*x
    W=P-S*S+D5*D5-k*k*S
    W0=W-W[8]*B
    return [a.mid() for a in [*[B[j] for j in range(8)],r,y,z,V[4],V[2],V[1],V[0],
            k,t,l,m,W[8],W0[4],W0[2],W0[1]]]

def system(vec):
    B=Poly(vec[:8]+[arb(1)])
    C=x**4+vec[7]/2*x**3
    r,y,z,a,b,c,d,k,t,l,m,v,e,f,g=vec[8:]
    D=r*C+y*x*x+z*x
    S=(B-D)*(B+D)+r*r*B+a*C+b*x*x+c*x+d
    T=k*B+t*C+l*x*x+m*x
    P=(S-T)*(S+T)+k*k*S+v*B+e*C+f*x*x+g*x
    # Direct chain rule
    DS=2*B+r*r
    DP=2*S+k*k
    viaB=DP*DS-2*T*k+v
    viaC=DP*(a-2*D*r)-2*T*t+e
    partials=[viaB*x**i for i in range(8)]
    partials[7]+=viaC*x**3*arb('0.5')
    partials.extend([DP*(2*r*B-2*D*C), -2*DP*D*x*x,-2*DP*D*x,
                     DP*C,DP*x*x,DP*x,DP,
                     2*k*S-2*T*B,-2*T*C,-2*T*x*x,-2*T*x,
                     B,C,x*x,x])
    def jets(p):
        L,R=p(x-1),p(x+1)
        return [L[j] for j in range(1,12)]+[R[j] for j in range(1,13)]
    return arb_mat([[v] for v in jets(P)]),arb_mat([jets(p) for p in partials]).transpose(),P

if __name__=='__main__':
    v=initial()
    for i in range(6):
        F,A,P=system(v)
        dx=A.solve(F)
        print(i,max(float(abs(z)) for z in F.entries()),max(float(abs(z)) for z in dx.entries()))
        v=[(a-b).mid() for a,b in zip(v,dx.entries())]
    print("separation",float(P(1)-P(-1)),float(P(x-1)[12]),float(P(x+1)[13]))
    print('norms',max(float(abs(z)) for z in v),max(float(abs(z)) for z in A.inv().entries()))
    if max(float(abs(z)) for z in F.entries())<1e-100:
        out='\n'.join(z.str(110,radius=False) for z in v)
        Path('centre156.txt').write_text(out+'\n',encoding='ascii')
