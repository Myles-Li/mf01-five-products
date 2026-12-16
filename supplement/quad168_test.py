from recurrence168 import *
import subprocess
def relations(kind,zero,mode='t'):
    R,W,S,C,F,j,e=system()
    a,b,c,s,d,r,h,u,g=R.gens();v=W[7]
    m=2*h-4*s*b-5*r*a/2
    L=[0*a,0*a,s,r-a*s/2]
    f,psi,A,V,Y=recover(W,S,C,L,m)
    gamma=g-F[19]
    base=[p.compose(*R.gens()[:8],gamma)for i,p in F.items()if i!=19]+list(f.values())
    # g repurposed as t or v, and reordered on output
    if zero:base.append(a)
    if mode=='t':
        base.append(v*g-psi)
        E=[x+g*y for x,y in zip(A,V)]
        base.append(g*gamma-(e[0].compose(*R.gens()[:8],gamma)-gamma*A[0]))
        den=1
    elif mode=='v':
        base.append(v-g)
        E=[g*x+psi*y for x,y in zip(A,V)]
        den=g
    elif mode=='g':
        base=list(F.values())+list(f.values())+([a] if zero else [])
        E=[v*x+psi*y for x,y in zip(A,V)]
        den=v
    else:raise ValueError(mode)
    q0=2*r-5*a*s/4
    q=s*q0
    if kind=='flat':
        base+=[q0,E[1]-3*a*E[0]/8]
    else:
        base.append(E[0]*j[1]-E[1]*j[0])
        if kind=='rank':
            x,y=[A[i]-V[i]*A[0] for i in (1,2)]
            h1,h2=[j[i]-V[i]*j[0] for i in (1,2)]
            base.append(4*x*x*h2-4*x*y*h1+q*h1*h1)
        for i in range(2 if kind=='rank' and mode=='t' else 0):
            base.append(4*E[i]**2*j[2]-4*E[i]*E[2]*j[i]+q*(den*j[i])**2)
        if kind=='both0':base.append(q0)
        elif kind=='rank':pass
        else:raise ValueError(kind)
    if mode=='g':return [p for p in base if p]
    T=R.gens()
    return [p.compose(*T[:7],T[8],T[7])for p in base if p]
def run(kind,zero,D,order,mode='t',tag='tmp/qq168.in'):
    eq=relations(kind,zero,mode)
    w=weights if mode=='g' else (1,2,3,3,4,4,5,7,13)
    write13(tag,eq,w)
    print(kind,zero,D,order,mode,flush=True)
    res=subprocess.run(['tmp/uvg168.exe',tag,'8',str(D),'1','233445dj' if mode=='g' else '2334457d',str(len(order)),'uv:'+order],
                       text=True,capture_output=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    print(res.returncode,res.stderr[:250],flush=True)
    for line in res.stdout.splitlines():
        if line.startswith(('pass','unit','variable','weight',str(D)+' ','36 ')):print(line,flush=True)
    return res
if __name__=='__main__':
    run('flat',0,36,'3833')
    run('rank',1,36,'3833')
    run('rank',0,36,'3')
