"""The first even direction with vanishing constant coefficient."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.infinite169 import gradient,tail,red
from agent_gate.finite169 import det
from flint import nmod_mat
if not __debug__:
    raise RuntimeError("enable assertions")

def check():
    Q,Gi=tail(True)
    (a,b,c,v),L,C,F=gradient()
    I=a*0+1
    O=a*0
    def value(f):
        return f.compose(I,6*I,O,O)
    assert list(map(value,C))==[O,9*I,O]
    assert value(F.derivative(2))
    for j in range(9,32,2):
        assert [Q[j,i].derivative(0)(0,1) for i in (0,2,4,6)]==[Q[j,6].derivative(0)(0,1)*s for s in (560,105,14,1)]
    def T(j,i,reverse=False):
        return sum(red(r)*b**(m[0]//2 if reverse else m[1]//2)for m,r in Q[j,i].to_dict().items())
    def minor(j,rev=False):
        return T(9,6,rev)*T(j,4,rev)-T(9,4,rev)*T(j,6,rev)
    P=4*b*b-b+1
    assert T(9,6)==10*(I-b)
    assert minor(11)==12*(I-b)*P
    assert minor(11,True).derivative(1).subs({'b':0})
    assert all(P(0,k,0,0)for k in range(13))
    r=12*b+6
    assert not (r*T(9,6)+6*T(9,4))%P
    V13=(r*T(13,6)+6*T(13,4))%P
    assert V13==10*b+9*I
    assert not (r*T(15,6)+6*T(15,4)-(12*b+12)*V13)%P
    assert Gi[6].derivative(0)(0,1)==50
    h,z=Gi[4].context().gens()
    assert Gi[4]==6300*h**3+700*h*z**2
    assert not ((50*r+6*(6300+700*b))*b**6+6*b)%P

    def mat(nums,k):
        W=list(zip(*(L[i]for i in nums)))
        return [list(row) for row in W[:5]+[W[5+k],W[8+k]]]
    def scalar(nums,k):
        W=mat(nums,k)
        return nmod_mat([[int(f(1,6,0,0)) for f in row] for row in W],13)
    X=(3,5,7,9,11)
    assert [int(scalar(X+(0,19),k).det()) for k in (0,2)]==[3,5]
    assert [int(scalar(X+(13,0),k).det()) for k in (0,2)]==[10,0]
    u=scalar(X+(13,0),2)
    ker,d=u.nullspace()
    assert d==1 and [int(ker[i,0]) for i in range(7)]==[4,10,10,1,2,1,1]
    D=det(mat(X+(13,0),2))
    db,dc=value(D.derivative(1)),value(D.derivative(2))
    d15,d19=[value(det(mat(X+(13,j),2)))for j in (15,19)]
    assert (db,dc,d15,d19)==(11*I,2*I,9*I,8*I)
    assert ((dc-7*db/2)*r+d15*(12*b+12)+d19*3*b)%P==6*b+6
    print("Exceptional ratio",P,"next determinant",(6*b+6))
if __name__=='__main__':
    check()
