"""Small local exploration for all even a with b=29-a."""
from layer_forms import forms
from local14 import local,mons
import flint as F
from math import comb
def chart(a,F):
    b=29-a
    R=F[9].context()
    r,s,t,d=R.gens()
    if a%4==2:
        # (x-1)(x^2+r*x+s)+t*x^2
        P=[-s,s-r,r+t-1,R.constant(1)]
    else:
        # (x-1)^3+r(x-1)^2+s(x-1)+t
        P=[-1+r-s+t,3-2*r+s,-3+r,R.constant(1)]
    q=[(((28+i)*P[i-1] if i else 0)-(a+i)*P[i])/32 for i in reversed(range(4))]
    q[-1]+=d
    return q
def shifted(a,p):
    b=29-a
    f=forms(a,b,p)
    y=chart(a,f)
    w=(1,2,1,1+min((a+2)//2,(b+1)//2)) if a%4==2 else (1,2,3,1+(b+3)//2)
    return [z.compose(*y) for z in f.values()],w
if __name__=='__main__':
    p=251
    for a in range(8,21,2):
        f,w=shifted(a,p)
        n=a//4 if a%4==0 else (32-a)//4
        m=(30-a)//2+1
        print("a",a,"weights",w,"ordinary",n*m)
        for d in range(10,26,2):
            if sum(1 for _ in mons(d,w))>830:break
            r=local(f,d,w,p)
            print(d,r[-1],r[-1]+n*m+71,flush=True)
