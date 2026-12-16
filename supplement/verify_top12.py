"""Sharper finite-centre count for the p1=0 (12,14) slice."""
from top28 import block,matrix,reduce_matrix
from verify_finite12 import finite_bound,weights,setup,per
if not __debug__:raise RuntimeError('enable assertions')
def bound():
    old=finite_bound()
    assert old==784
    G,I=setup()
    assert per(28,I)==40
    N,L=matrix(G)
    assert (N,len(L))==(1152,1760)
    A=reduce_matrix(N,L)
    assert A.ncols()-A.rank()==42
    print('single-layer alternative upper',16-(42-40),flush=True)
    # For the two-layer count we return to the original 939, without
    # including the two extra dependencies that only hold modulo >28.
    N,L=block(29,30)
    assert (N,len(L))==(2724,4477)
    A=reduce_matrix(N,L,10)
    assert A.ncols()-A.rank()==23
    print('two layers over Q:',N,len(L),A.ncols(),A.nrows(),23,flush=True)
    M=lambda k:sum(k+1-2*j for j in range(k//2+1))
    overlap=2*M(30)-M(21)-M(25)-31
    assert overlap==167
    extra=939+23-overlap
    assert extra==795
    k=3794;D=83+4*k
    count=0
    for j in (1,2,3):
        for i in range(31-2*j,2*k+21):
            assert 2*j+i>30 and D-2*i-3*j+1>27 and D-2*i>41 and i-1>15
            count+=1
    assert count==6*k-18
    thick=0
    for i in range(15,k+17):
        assert 2+2*i>30 and D-3-4*i>=0 and D-4*i>15 and D-3-4*i+i>41
        thick+=1
    assert thick==k+2
    accounted=weights()-7+extra+182+353+13
    assert accounted==88925
    assert 1675+23*k-accounted==12
    print('accounted',accounted,'left',12)
if __name__=='__main__':bound()
