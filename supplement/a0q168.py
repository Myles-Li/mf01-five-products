"""The unshifted first square-root coefficient a = 0 at (12,14)."""
from columns168 import weights,nmod_mpoly_ctx,prod,root,deg,write13
from lastgate import forms
import subprocess
if not __debug__:raise RuntimeError("keep assertions")
def equations():
    R=nmod_mpoly_ctx.get(tuple('bcdfhvug'),13)
    b,c,d,f,h,v,u,g=R.gens()
    H=[b**0,b*0,b,c,d,f,h]
    W=prod(H,H,6)+[v]
    P=W+[0*b]*5+[-u*x for x in W]+[0*b]*12
    P[19]-=g
    F,L,j,e,Q=forms(P)
    B=root(root(P,16),8)
    q=[2*L[2]-B[2]*L[0],2*L[3]-B[3]*L[0]]
    br=lambda x,y:x[0]*y[1]-x[1]*y[0]
    D=br(j,q)
    X=br(j,e)
    Y=br(e,q)
    Z=L[0]*D**2-4*X*Y
    T=X*Q[2]+L[0]*(Y*j[2]-D*e[2])
    return R,list(F.values())+[T,Z],(L,j,e,Q)
def run(A,top,order,exe='tmp/a0rank168.exe',tag='tmp/a0q168'):
    write13(tag+'.in',A,weights[1:])
    with open(tag+'.log','w') as out:
        r=subprocess.run([exe,tag+'.in','7',str(top),'2','34567dj',str(len(order)),'uv:'+order],stdout=out,
                       creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    for t in open(tag+'.log'):
        if t.startswith(('pass','variable','unit','zero',str(top)+' ','weight')):print(t.strip())
    assert not r.returncode
    with open(tag+'.log') as fp:return fp.read().strip().splitlines()[-1]
if __name__=='__main__':
    R,A,_=equations()
    b=R.gens()[0]
    print('b=0')
    assert run(A+[b],93,'757','tmp/a0fall168.exe','tmp/a0verify_b0')=='variable 5 unit at weight 49'
    print('b!=0')
    assert run(A,108,'0','tmp/a0watch168.exe','tmp/a0verify_b')=='zero at 108 exponents (b,v,u,g) 0 0 1 5'
    print('PASS: a=0 excluded')
