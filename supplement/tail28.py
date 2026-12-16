"""Differential of the six equations at x^32+p2 x^30+p4 x^28."""
from flint import fmpq_poly,fmpq_mat,fmpq
from layer_audit import coefficients
from math import comb
from itertools import combinations
z=fmpq_poly([0,1])
one=z**0
K=(4*z-1)*(2240*z**3-6160*z**2+4004*z-715)
K3=K//(4*z-1)
def deriv(U,V,i):
    # Dual number multiplication, inverted series, derivative of x^(1/2) at infinity.
    X=[one]+[one*0 for j in range(25)]
    X[2],X[4]=U*one,V*one
    def pert(P,H,d):
        s=[one];t=[one*0]
        for k in range(1,d+1):
            s.append((P[k]-sum(s[l]*s[k-l] for l in range(1,k)))/2)
            t.append(H[k]/2-sum(s[l]*t[k-l] for l in range(1,k)))
        return s,t
    Y=[one*int(j==i) for j in range(26)]
    S,T=pert(X,Y,16)
    B,C=pert(S,T,8)
    def err(k):
        return (sum(S[j]*S[k-j] for j in range(k-16,17))-X[k],
                sum(2*S[j]*T[k-j] for j in range(k-16,17))-Y[k])
    out={9:sum(2*B[j]*C[9-j] for j in range(1,9))-T[9]}
    for j in (17,18,19):out[j]=err(j)[1]
    div=[];dot=[]
    for i in range(6):
        p,q=err(20+i)
        div.append(p-sum(B[j]*div[i-j] for j in range(1,i+1)))
        dot.append(q-sum(C[j]*div[i-j]+B[j]*dot[i-j] for j in range(1,i+1)))
    out[21]=dot[1]-C[1]*div[0]/2
    out[25]=dot[5]
    return out

def det(A):
    if not A:return one
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in A[1:]]) for i,v in enumerate(A[0]))
if __name__=='__main__':
    for U,V,F in [(1,z,K3),(0,1,z),(2,1,z)]:
        tab=[deriv(U,V,k) for k in (1,3,5,7,9)]
        print('U V',U,V)
        for n in (3,4,5):
            g=F
            for J in combinations((9,17,19,21,25),n):
                g=g.gcd(det([[v[j] for j in J] for v in tab[:n]]))
            print(n,g)
        if U!=1:
            for i in tab:print(i)

