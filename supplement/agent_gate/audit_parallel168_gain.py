"""Check gain, the s=0 block, and two evaluations of both original matrix halves."""
from audit_parallel168_special import read_piece, read, read_row, unpack, specialize, folder, nmod_mat, struct
from math import comb

def matrices():
    key1,A=read_piece(0,300)
    key2,B=read_piece(300,855)
    assert key1==key2
    def mon(k,pt):
        r=1
        for i,x in enumerate(pt):r=r*pow(x,(k>>(7*(5-i)))&127,13)%13
        return r
    for b,pt,g in [(5,[7,3,6,8,8,11],7),(11,[6,5,7,11,0,8],0)]:
        Y=nmod_mat([[mon(k,pt)]for k in key1],13)
        M=nmod_mat([specialize(l,b,300)+specialize(r,b,555)for l,r in zip(A,B)],13)
        assert M*Y==nmod_mat([[0]for _ in range(770)]+[[g*g*x] for x in [1]+pt],13)
        print('All 770 equations and seven targets at b',b)
    path=[list(map(int,line.split()))for line in (folder/'path.txt').read_text().splitlines()]
    _,d,eq,k,pivot,*g=map(int,(folder/'gain.txt').read_text().split())
    assert (d,eq,k,pivot)==(77,6,171800789121,2)
    assert len(g)==770 and min(g)>=0 and max(g)<=12
    rows=[]
    for first,last in [(0,300),(300,855)]:
        with (folder/f'mat{first}.bin').open('rb')as f:
            read(f,6+770)
            for i in range(770):read_row(f)
            dim=read(f,79)
        with (folder/f'extra{first}.bin').open('rb')as f:
            assert read(f,1)==(eq,) and struct.unpack('<Q',f.read(8))==(k,)
            de,data=read_row(f)
            assert de==d and not f.read()
            rows.append(unpack(d,data,dim,first,last))
    def spec(f,w,deg=0):
        # Taylor at b=2 by binomial theorem.
        n=sum(x*((comb(k,deg)*pow(2,k-deg,13))%13)for k,x in enumerate(f) if k>=deg)
        return [v%13 for v in struct.unpack('<'+'H'*w,n.to_bytes(2*w,'little'))]
    def series(j):
        M=[spec(l,300,j)+spec(r,555,j)for l,r in zip(A[:770]+[rows[0]],B[:770]+[rows[1]])]
        N=nmod_mat([[-x for x in g]+[1]],13)*nmod_mat(M,13)
        return M[:-1],list(map(int,N.tolist()[0]))
    M,Z=series(0)
    assert not any(Z)
    _,N=series(1)
    print('gain numerator constant identically zero on 855 columns')
    idx=sorted([r[3]for r in path[1:]]+[pivot])
    assert len(set(idx))==771
    M=nmod_mat([[row[i]for i in idx]for row in M+[N]],13)
    assert M.det()==6
    print('constant block determinant',M.det())
matrices()
