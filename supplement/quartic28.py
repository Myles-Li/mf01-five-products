"""Exact mixed derivative at the point P=x^32+x^28."""
from flint import fmpq_mpoly_ctx,fmpq,fmpq_mat
def evaluate(X):
    def root(f,m):
        s=[f[0]]
        for k in range(1,m+1):s.append((f[k]-sum(s[i]*s[k-i] for i in range(1,k)))/2)
        return s
    S=root(X,16)
    B=root(S,8)
    def g(k):
        return sum(S[i]*S[k-i] for i in range(k-16,17))-X[k]
    d=[]
    for i in range(6):
        d.append(g(20+i)-sum(B[j]*d[i-j] for j in range(1,i+1)))
    return [sum(B[j]*B[9-j] for j in range(1,9))-S[9],g(17),g(18),g(19),d[1]-B[1]*d[0]/2,d[5]]
def mixed():
    R=fmpq_mpoly_ctx.get(('a','b','c','d'))
    a,b,c,d=R.gens()
    X=[R.constant(0)]*26
    X[0]=X[4]=R.constant(1)
    X[2]=8*a/7;X[6]=a
    X[3]=8*b/7;X[7]=b
    X[1]=c;X[9]=d
    fs=evaluate(X)
    return fmpq_mat([[f.to_dict().get(m,0) for f in fs] for m in [(0,0,1,0),(0,0,0,1),(1,1,0,0)]])
if __name__=='__main__':
    A=mixed();print(A,A.rank())

