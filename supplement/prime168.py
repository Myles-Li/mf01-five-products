"""Check the primary-coordinate exclusions after scalar_fibers168.cpp."""
from pathlib import Path
import sys
def residual(b,vals):
    c,d,f,h,v,u=vals
    T=[1,1,b,c,d,f,h]
    def square(H,i):
        return sum(a*H[i-j]for j,a in enumerate(H)if 0<=i-j<len(H))%13
    W=[square(T,i)for i in range(7)]+[v]
    P=W+[0]*5+[-u*y for y in W]+[0]*12
    S=[1]
    for i in range(1,17):
        S.append(7*(P[i]-square(S,i))%13)
    assert S[:7]==T
    g=(P[19]-square(S,19))%13
    return g,(g**13-sum(t**13*u**(19-i)for i,t in enumerate(W)))%13
def check(fn):
    left=[];seen=set()
    for line in Path(fn).read_text(encoding='utf-8-sig').splitlines():
        z,k,kind,*tail=line.split()
        b=int(z)
        assert b not in seen
        seen.add(b)
        if kind=='excluded':continue
        vals=list(map(int,tail))
        assert kind=='candidates'and len(vals)==6 and all(-1<=i<=12 for i in vals)
        if 0 in vals[-2:]:continue
        if -1 not in vals:
            g,w=residual(b,vals)
            print(b,vals,g,w)
            if not g or w:continue
        left.append(b)
    assert sorted(seen)==list(range(13))
    print('require auxiliary charts',left)
    assert left==[4,10]
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else 'tmp/nonpar/sfib.log')
