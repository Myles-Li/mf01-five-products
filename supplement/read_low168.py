"""Read the sector of the derived equations below the chosen weight."""
from columns168 import *
def low(path='tmp/qderived.log',bound=24):
    R=nmod_mpoly_ctx.get(tuple('abcdfhvug'),13)
    ps=[]
    for line in open(path):
        if not line.startswith('derived '):continue
        d,n,*words=map(int,line.split()[1:])
        if d>bound:continue
        assert n*2==len(words)
        eq={}
        for m,c in zip(words[::2],words[1::2]):
            L=tuple((m>>(7*(8-i)))%128 for i in range(9))
            assert sum(x*y for x,y in zip(L,weights))==d and L not in eq
            eq[L]=c
        ps.append(R.from_dict(eq))
    return ps
if __name__=='__main__':
    from collections import Counter
    p=low()
    print(Counter(map(deg,p)))
    for x in p:
        if deg(x)<=8:print(x)

