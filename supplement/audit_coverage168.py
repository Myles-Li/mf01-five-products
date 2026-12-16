"""Combinatorial and elementary checks at the entry to the proof."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("enable assertions")

def check():
    pairs={(a,b) for a in range(1,17) for b in range(a,34-a) if a*b>=168}
    hi={p for p in pairs if sum(p)>=28}
    def minimal(f):
        return {p for p in f if not any(u<=p[0] and v<=p[1] and (u,v)!=p for u,v in f)}
    assert len(hi)==50 and minimal(hi)=={(7,24),(8,21)}|{(a,28-a) for a in range(9,15)}
    assert pairs-hi=={(10,17),(11,16),(12,15),(13,14),(13,13),(12,14)}
    assert minimal(pairs)=={(7,24),(8,21),(9,19),(10,17),(11,16),(12,14),(13,13)}
    base={(7,24),(8,21),(9,19),(10,17),(11,16),(12,15),(13,13)}
    assert {p for p in pairs if all(p[0]<a or p[1]<b for a,b in base)}=={(12,14)}
    assert {p for p in pairs if p[0]*p[1]==168}=={(7,24),(8,21),(12,14)}
    assert max(a*b for a in range(1,17) for b in range(a,34-a)if a*b<168)==165
    assert 165**4<60**5<168**4
    print('Endpoint sums for scores >=168',sorted(Counter(map(sum,pairs)).items()))
    # A strict drop at any gate in the initial chain, with first-step
    # failure bounded by degree 1. The top coefficient cannot cancel
    # against a smaller basis element.
    assert [((1<<i)+((1<<i)//2))*(1<<(4-i)) for i in range(5)]==[16,24,24,24,24]
    # Algebra over F13 for the classification of the two triple roots.
    # Test the identities symbolically to avoid prime field sampling.
    from flint import nmod_mpoly_ctx,nmod_mat
    A,B,C=nmod_mpoly_ctx.get(('A','B','C'),13).gens()
    v=[A**0,3*A,3*A*A+B,A**3+A*B+C]+[0*A]*7
    def root(x,n):
        s=[A**0]
        for i in range(1,n+1):
            s.append((x[i]-sum((s[j]*s[i-j] for j in range(1,i)),0*A))/2)
        return s
    H=root(v,10);U=root(H,5)
    D=B**3+10*C*C
    assert H[9]==10*C*D and H[10]==3*(A*C+7*B**2)*D and U[5]==-B*C
    L=nmod_mat([[9,9,10,3,0],[9,4,6,6,0],[2,2,0,0,1],[1,1,7,6,4],[0,0,0,0,7]],13)
    assert L.rank()==4 and L*nmod_mat([[8],[5],[1],[1],[0]],13)==nmod_mat(5,1,13)
    assert nmod_mat([[L[i,j]for j in (0,1,4)]for i in range(5)],13).rank()==3
    print('Finite endpoint triple-root interface passed')
if __name__=='__main__':check()
