"""Analyze the residual fiber a=b=0,d=1 of the finite projection."""
from fiber391 import forms,ctx,nmod_mpoly_ctx
R=nmod_mpoly_ctx.get(tuple("chv"),13)
c,h,v=R.gens()
def setup():
    z=c*0;I=z+1
    f=-c*(c*c+h)
    H=[I,z,z,c,I,f,h]
    W=[sum(H[i]*H[n-i]for i in range(n+1))for n in range(7)]+[v]
    def system(u,g):
        P=W+[z]*5+[-u*x for x in W]+[z]*12
        P[19]-=g
        return forms(P)
    u=-system(z,z)[0][17]
    g=-system(u,z)[0][19]
    F,L,j,e,Q=system(u,g)
    assert F[9]==F[17]==F[19]==0
    return [F[18],F[21],F[25]],W,u,g,L,j,e,Q

A,W,u,g,L,j,e,Q=setup()
p,q,r=A
t=p.resultant(q,'v')
s=p.resultant(r,'v')
w=q.resultant(r,'v')
d=t.resultant(s,'h').gcd(t.resultant(w,'h'))

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import permutations
def det3(mat):
 return sum((mat[0][i]*mat[1][(i+1)%3]*mat[2][(i+2)%3]-mat[0][i]*mat[1][(i+2)%3]*mat[2][(i+1)%3])for i in range(3))
disc=det3([[p.derivative(t)for t in range(3)] for p in A])
print("at zero",disc.subs({'c':0,'v':0}),disc.subs({'c':0,'v':0})%(h*h-5))
assert d.degrees()==(226,0,0)
assert disc.subs({'c':0,'v':0})%(h*h-5)==4
assert [x.subs({'c':0})for x in A]==[12*h**3+5*h+9*v*v,6*h*v+8*v**3,2*h**3*v+5*h*v+v**3]
assert u.subs({'c':0})==3*h*v and g.subs({'c':0})==5*h*h*v+4*v
seen=[]
for factor,exp in d.factor()[1]:
 if factor==c:continue
 field=fq_default_ctx(modulus=fmpz_mod_poly_ctx(13)([int(factor[i,0,0])for i in range(factor.degrees()[0]+1)]),var='C',fq_type='FQ_NMOD')
 C=field.gen();ring=fq_default_poly_ctx(field);t0=ring.gen()
 def ev(P,H,V):
    return sum((int(k)*C**i*H**j*V**l for (i,j,l),k in P.to_dict().items()),ring(0))
 k=ev(t,t0,field(0)).gcd(ev(s,t0,field(0))).gcd(ev(w,t0,field(0)))
 assert k.degree()==1
 H=-k[0]/k[1]
 M=ev(p,H,t0).gcd(ev(q,H,t0)).gcd(ev(r,H,t0))
 assert M.degree()==1
 V=-M[0]/M[1]
 value=lambda Z:ev(Z,H,V)[0]
 U,G=value(u),value(g)
 diff=G**13-sum((value(k)**13*U**(19-i) for i,k in enumerate(W)),field(0))
 if diff==0:
    seen.append(factor)
    assert G==0 and U!=0
    aa=sum((value(p)*t0**(7-i)for i,p in enumerate(W)),ring(0))
    z0=(t0**13-U).gcd(aa)
    assert z0.degree()==1 and all(k%2==0 for x,k in (aa//z0).factor()[1])
    if factor==c**4+5:
        assert H==C**2 and V==3*C and value(disc)==0
    else:
        assert factor==c**8+11*c**4+8 and value(disc)!=0
    print(factor, 'Jac',value(disc)==0,'u',U,'v',V,'c',C,'h',H)

assert len(seen)==2
def cv(x):return x.compose(c,c*c,3*c)%(c**4+5)
def der(x):return cv(3*x.derivative('c')+c*x.derivative('h'))
JJ=list(map(cv,j))
LL=list(map(der,L))
EE=list(map(der,e))
QQ=[2*LL[0]*LL[2],2*LL[0]*LL[3],2*LL[2]*LL[3]]
# subtract L4^2 B6, B5, B3 
B=[c**0]
for i in range(1,6):
    H=[c**0,0*c,0*c,c,c**0,-c*(c*c+h)]
    B.append((cv(H[i])-sum(B[k]*B[i-k]for k in range(1,i)))/2)
QQ=[(q-LL[0]**2*B[k])%(c**4+5) for q,k in zip(QQ,[2,3,5])]
print('du,dg',der(u),der(g))
print(JJ,LL,EE,QQ)
for m,n in [(0,1),(0,2),(1,2)]:
 br=lambda x,y:x[m]*y[n]-x[n]*y[m]
 print((br(JJ,QQ)**2-4*br(JJ,EE)*br(EE,QQ))%(c**4+5))

assert all(not der(p)for p in A)
assert all(not cv(y) for y in L+e)
assert cv(p.derivative('c')*q.derivative('h')-p.derivative('h')*q.derivative('c'))==0
assert cv(p.derivative('c')*q.derivative('v')-p.derivative('v')*q.derivative('c'))!=0
assert JJ==[8*c*c,4*c,6*c**3] and LL==[0,0,8*c,10]
assert EE==[11*c,10,0] and QQ==[0,0,4*c]
assert (br(JJ,QQ)**2-4*br(JJ,EE)*br(EE,QQ))%(c**4+5)==3

