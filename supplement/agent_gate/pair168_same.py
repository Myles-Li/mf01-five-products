"""Triple-center variation under (12,14), using the adjustable quartic term."""
from pair168_centers import *
for A in [5,-5]:
    z=Poly([0,1],13)
    basis=[z**2,z**3,z**4*(1-A*z)**12,-12*z**5*(1-A*z)**11]
    def jet(P):
        h=[z[1]];u=[z[1]]
        for i in range(1,12):
            h.append(((z**2+1)[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
            u.append((h[i]-sum(u[k]*u[i-k]for k in range(1,i)))/2)
        H=[z[0]];U=[z[0]]
        for i in range(1,12):
            H.append(P[i]/2-sum(h[k]*H[i-k]for k in range(1,i)))
            U.append(H[i]/2-sum(u[k]*U[i-k]for k in range(1,i)))
        return [int(w)for w in [H[9],H[10],U[5],H[11],U[6]]]
    from flint import nmod_mat
    M=nmod_mat([jet(P)for P in basis],13)
    v=M.transpose()
    K=nmod_mat([row[:3]for row in v.tolist()[:3]],13)
    rhs=nmod_mat([[row[3]]for row in v.tolist()[:3]],13)
    ans=[int(x[0])for x in (-K.inv()*rhs).tolist()]+[1]
    W=nmod_mat([ans],13)*M
    print("center",A,"solution",ans,"residual",W)
    assert W[0,3] and W[0,4]
    assert (3*560*A*A+14)%13
