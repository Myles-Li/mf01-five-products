"""Exact 2-row criterion for 176. Matrices are given as polynomial factors."""
from cert176 import *
from matrix176 import gate_blocks
from flint import nmod_mat
def factors():
    v=verify(report=False)
    projection=[[one,nil]+[nil]*7,[nil,one]+[nil]*7]
    for k,r in zip(hidden,v):
        for i in range(2):projection[i][k]=-r[i]
    ee,args,ct,cu,matrix,gate=prepare()
    return projection,matrix,gate

def check_pairs():
    A,B,c,d,e,f=T.gens()[:6]
    def times_t(r,s):return (A*s,r+B*s)
    def det(x,y):return x[0]*y[1]-x[1]*y[0]
    x,y=(c,d),(e,f)
    assert det(x,times_t(*x))==c*c+B*c*d-A*d*d
    assert det(y,times_t(*y))==e*e+B*e*f-A*f*f
    assert det(times_t(*x),times_t(*y))==-A*det(x,y)

def sample(info,params):
    # This sample exercises the matrix convention only. The polynomial proof
    # of equivalence uses the seven checked column identities.
    Z,A,B,D=params
    ev=lambda f:int(f(Z,A,B,0,D,0,0))
    p,matrix,gate=info
    proj=nmod_mat([[ev(x)for x in row]for row in p],13)
    assert proj.rank()==2
    def block(cols):
        return nmod_mat([[ev(x)for x in col]for col in cols],13).transpose()
    large=[block(cols)for cols in matrix()]
    atoms=[block(cols)for cols in gate()]
    phi,omega=gate_blocks(atoms,(A-3*Z)%13)
    def cat(mats):return nmod_mat([r for m in mats for r in m.transpose().tolist()],13).transpose()
    def firsttwo(mat):return nmod_mat(mat.transpose().tolist()[:2],13).transpose()
    main=cat(large)
    full=cat(large+[phi,omega])
    compressed=proj*cat(large+[firsttwo(phi),firsttwo(omega)])
    assert compressed.nrows()==2 and compressed.ncols()==67
    assert 9-main.rank()==2-(proj*main).rank()
    assert 9-full.rank()==2-compressed.rank()
    print('Example parameters',params,'ranks',main.rank(),full.rank(),compressed.rank())

if __name__=='__main__':
    check_pairs()
    sample(factors(),(1,2,3,4))
