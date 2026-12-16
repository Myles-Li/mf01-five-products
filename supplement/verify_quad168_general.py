"""Two charts and selected coefficients for the degree-two quotient at (12,14)."""
import subprocess
from pathlib import Path
from columns168 import columns,weights,inputs,det,deg,write13
from recurrence168 import recover
from quad168_test import system,relations
from quadratic168 import weights as wt
from read_low168 import low
if not __debug__:raise RuntimeError('assertions required')
def pullback():
    R,W,H,C,F,j,e=system()
    a,b,c,s,d,r,f,u,g=R.gens()
    image=(a,b,c,d,f,H[6],W[7],u,g)
    subst=lambda p:p.compose(*image)
    R0,W0,H0,G0,j0,high,M,XY=columns()
    assert W==[subst(p) for p in W0]
    assert H==[subst(p) for p in H0]
    assert j==[subst(p) for p in j0]
    assert [subst(p)for p in high]==list(F.values())[:6]
    def checkrow(row):return subst(row[0])+s*subst(row[1])+r*subst(row[2])
    z=0*a
    m=2*f-4*s*b-5*r*a/2
    res,psi,A,V,Y=recover(W,H,C,[z,z,s,r-a*s/2],m)
    v=W[7]
    expected=[z,z,*res.values(),F[22],F[23],F[24],F[25],v*H[16]-g*C[4],
           v*subst(G0[26])-g*psi,(v*A[0]+psi)*j[1]-(v*A[1]+W[1]*psi)*j[0]]
    assert [checkrow(row)for row in M]==expected
    assert [checkrow(row)for row in XY]==[A[i]-V[i]*A[0] for i in (1,2)]
    delta=det([row[1:] for row in M[:2]])
    assert subst(det([(row[2],row[0])for row in M[:2]]))==s*subst(delta)
    assert subst(det([(row[0],row[1])for row in M[:2]]))==r*subst(delta)
    second=relations("rank",False,"g")
    first=inputs(project=True)
    assert len(first)==45 and len(second)==18
    assert subst(first[-1])==subst(delta)**2*second[-1]
    assert second[-2]==expected[-1]
    print("coordinate change, 15 linear equations and both projections agree",flush=True)
    return first,second,delta,subst

def solve(polys,w,D,tag):
    fn='tmp/quad_general_'+tag
    write13(fn+'.in',polys,w)
    letters=''.join({13:'d',19:'j'}.get(i,str(i))for i in w[1:])
    print(tag,len(polys),'input equations',sum(map(len,polys)),'terms',flush=True)
    with open(fn+'.log','w')as out:
        subprocess.run(['tmp/qproof168.exe',fn+'.in','8',str(D),'1',letters,'2','uv:08'],
                       stdout=out,check=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    log=Path(fn+'.log').read_text()
    for line in log.splitlines():
        if line.startswith(('zero','unit','pass','variable','weight',str(D)+' ')):print(line,flush=True)
    return log,fn+'.log'

def verify():
    first,second,delta,subst=pullback()
    log,path=solve(first,weights,65,'coeff')
    assert 'pass 0 new 173 ' in log and 'pass 1 new 88 ' in log
    assert 'first 31' in log and 'first 6' in log
    extra=low(path)
    assert len(extra)==60 and max(map(deg,extra))==24
    assert len([x for x in extra if deg(x)==6])==1
    assert 4*delta in extra
    print("first 60 consequences. One forces the two-row determinant to vanish",flush=True)
    log,_=solve(second+[subst(p)for p in extra],wt,38,'quotient')
    assert log.strip().endswith('variable 8 unit at weight 38')
    print('PASS: gamma^2 = 0, excluding the general quadratic quotient')
if __name__=='__main__': verify()
