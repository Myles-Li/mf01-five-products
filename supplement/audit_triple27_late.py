"""The two residue conditions at weight 12. Standard library only."""
from audit_triple169_late import O,product,cubic,root,mul,add,scale
def rows(v,omega):
    # z here means t^2. Endpoint separation is not encoded as z.
    p=product(cubic(1,1,6),cubic(-1,v,6*v*v))+[O]*26
    p[8]=(0,0,0,0,0,omega,0)
    p[9]=(0,0,0,0,0,0,(2*9*omega*(1-v))%13)
    H=root(p,25)
    B=root(H,8)
    return add(H[21],scale(-2,H[19]),H[17]),add(*(mul(H[25-j],B[j])for j in range(9)))
def coefficients(values):
    # 1-(v-c)^12 is the indicator polynomial of c over the prime field.
    return [values[0]]+[-sum(i**(12-j)*x for i,x in enumerate(values))%13 for j in range(1,13)]
def check():
    for omega in range(13):
        delta=(9-4*omega)%13
        for col in (0,1):
            sample=[rows(v,omega)[col]for v in range(13)]
            assert all(not any(x[i]%13 for i in range(6))for x in sample)
            p=coefficients([(x[6]+delta*(x[1]//13))%13 for x in sample])
            assert not any(p[7:])
            p[0]=(p[0]+p[5])%13
            p[1]=(p[1]+p[6])%13
            a=((1-omega)if col==0 else (8-5*omega))%13
            assert p[:5]==[a,(-a)%13,0,0,0]
        if omega in (5,8,11):
            print("omega, delta, R2, R3, L4, 2L4+L2",omega,delta,(1-omega)%13,(8-5*omega)%13,(6+9*omega)%13,(24+25*omega)%13)
if __name__=="__main__":check()
