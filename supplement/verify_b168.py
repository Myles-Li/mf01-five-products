"""Exact closure and obstruction, b=a=1. Inputs are from border_rank.cpp."""
import numpy as np
from fixed_action168 import build
from close_action168 import close
from flint import nmod_mat
def verify(fn):
    B,A=build(fn)
    assert len(B)==1046 and B[0]==(0,)*6
    ref,M=close(A)
    assert len(ref)==420
    c,d,f,h,v,u=M=[nmod_mat(x.tolist(),13)for x in M]
    I=c**0
    O=0*c
    Y=[I,I,I,c,d,f,h]
    W=[sum((x*Y[i-j]for j,x in enumerate(Y[:i+1])),O)for i in range(7)]+[v]
    P=W+[O]*5+[-u*x for x in W]+[O]*12
    H=Y[:]
    for i in range(7,17):
        H.append((P[i]-sum((H[k]*H[i-k]for k in range(1,i)),O))*7)
    def G(i):return sum((H[k]*H[i-k]for k in range(i-16,17)),O)-P[i]
    assert G(20)**3==O
    print('L4^3=0')
    return M
if __name__=='__main__':
    verify("tmp/bphi.rel")
