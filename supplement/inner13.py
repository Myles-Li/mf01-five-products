"""Square direction at Z=0. Solve coefficients x^13 to x^29 in scaled variables."""
from math import comb
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
def scaled():
    T=fmpq_mpoly_ctx.get(('m','n'))
    m,n=T.gens();o=m*0;one=o+1
    P=[o]*33
    for i,c in enumerate((one,m,n)):
        for j in range(14):
            P[2*j+i]+=(-1)**(13-j)*comb(13,j)*c
    for i in range(13):
        P[2*i+1]-=2*(one+m+n)*(-1)**(12-i)*comb(12,i)*13/(2*i+1)
    def part(f,w):return T.from_dict({t:c for t,c in f.to_dict().items()if t[0]+2*t[1]==w})
    Y=[o]*17
    def sq(j):return sum((Y[i]*Y[j-i]for i in range(max(0,j-16),min(j,16)+1)),o)
    Y[13]=one
    for j in range(12,-1,-1):Y[j]=(part(P[13+j],0)-sq(13+j))/2
    assert not any(part(sq(j)-P[j],0)for j in range(13,30))
    A=fmpq_mat([[2*Y[j-i](0,0)if 0<=j-i<=16 else 0 for i in range(17)]for j in range(13,30)]).inv()
    for k in (1,2):
        g=[part(P[j]-sq(j),k)for j in range(13,30)]
        for i in range(17):Y[i]+=sum(A[i,j]*g[j]for j in range(17))
    assert not any(part(sq(j)-P[j],k) for j in range(13,30)for k in range(3))
    def val(v):
        assert v.q%13!=0
        return int(v.p)*pow(int(v.q),-1,13)%13
    return [[val((sq(j)-P[j]).to_dict().get(k,fmpq(0))/(169 if k==(0,0)else 13)) for k in ((0,0),(1,0),(0,1),(2,0))]for j in range(12,2,-1)]
if __name__=='__main__':print(scaled())
