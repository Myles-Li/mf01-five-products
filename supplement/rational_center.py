"""Prime-field points of the six-equation system with p1=0."""
from lastgate import inputs,forms
import subprocess
def rational():
    p=103
    T,w,P=inputs(12,14,(1,),p)
    F,L,j,e,l=forms(P)
    file='tmp/c103.txt'
    with open(file,'w')as f:
        for h in F.values():
            print(len(h),file=f)
            for m,c in h.to_dict().items():print(int(c),*m,file=f)
    s=subprocess.check_output(['tmp/rat103.exe',file],text=True)
    pts=[tuple(map(int,h.split()))for h in s.splitlines()]
    assert len(set(pts))==len(pts)
    g=sum(P[1::2])
    print(len(pts),'points, distinct-value points',[(m,int(g(*m)))for m in pts if g(*m)])
    return pts
if __name__=='__main__':rational()
