"""Leading residuals for high 14, low 12 in unit cubic square branch."""
from math import comb
from flint import ctx,nmod_poly,nmod_mpoly_ctx,nmod_mat
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
x=nmod_poly([0,1],13)
# v/z huge; unit Q at bounded v/z
def root(W):
 Y=[x**0]
 for n in range(1,14):
  Y.append((W[n]-sum(Y[j]*Y[n-j] for j in range(1,n)))/2)
 return [sum((Y[j]*Y[i-j]for j in range(i-13,14)),0*x) for i in (14,15)]
assert root([x**0,x]+[x*0]*12)[0]==-6*x**14
g,h=root([x**0]+[(-1)**(n+1)*x for n in range(1,13)]+[x*0])
assert g.gcd(h)==x*x*(x+1)and int(g.derivative()(-1))
print('unit Q test gcd',g.gcd(h))
# p=13, q=Q, a=r1, b=r2
T=nmod_mpoly_ctx.get(('p','q','a','b'),13)
p,q,a,b=T.gens()
U=[p*0]
for i in range(1,13):
 L=comb(13,i)//13-comb(12,i)*pow(13+i,-1,13)
 assert (L+2*(-1)**i*pow(i,-1,13))%13==0
 U.append((L*p+comb(12,i)*q+int(i==1)*a+int(i==2)*b)/2)
J=[sum(U[i]*U[j-i] for i in range(j+1))for j in [12,11,10,9]]
coef=lambda X: [int(f.to_dict().get(X,0)) for f in J]
m=[coef(k)for k in [(2,0,0,0),(1,1,0,0),(0,2,0,0),(1,0,1,0),(1,0,0,1),(0,1,1,0)]]
M=nmod_mat(m,13).transpose()
assert M.tolist()==[[11,12,6,6,9,6],[8,8,4,9,3,7],[6,9,12,3,8,6],[7,1,11,8,2,7]]
assert nmod_mat([m[i] for i in [2,5,3,4]],13).det()
print('quadratic table');print(M)
# p=1, a,b free. Compatibility through both 3x3 minors.
F=[u.subs({'p':1})for u in J]
M1=F[0].derivative(2)*F[1].derivative(3)-F[0].derivative(3)*F[1].derivative(2)
def residual(k):
 return (F[0].derivative(2)*F[k].derivative(3)-F[0].derivative(3)*F[k].derivative(2))*F[1]+(F[k].derivative(2)*F[1].derivative(3)-F[k].derivative(3)*F[1].derivative(2))*F[0]-M1*F[k]
assert residual(2).gcd(residual(3))==1
B=[u.subs({'b':0})for u in F]
p0=q-2;p1=q*q+10*q+4
assert B[0].resultant(B[1],2).gcd(p0*p1)==p0*p1 and B[0].resultant(B[1],2).degrees()[1]==3
for d,k in [(p0,9+q*0),(p1,q+4)]:
 z=[(v+v.derivative(2)*(k-a))%d for v in B]
 assert not z[0] and not z[1] and z[2].gcd(d)==1 and k.gcd(d)==1
 assert B[0].derivative(2).gcd(d)==1
L=x*x+10*x+6
for y in [6*x+12,7*x+4]:
 assert not (y*y+10*y+4)%L
assert not ((5*x+12)**2-7)%L and all(L(k) for k in range(13))
print('first two rows give', (p0*p1).factor())
# 1+eta dominates. Normalized a=1, b=2, q=4 in the first case.
R=[J[i].derivative(0).subs({'p':0,'q':0,'a':1,'b':2}) for i in range(3)]
assert [int(g[(0,0,0,0)]) for g in R]==[11,2,6]
assert [(v-4*s)%13 for v,s in zip([11,2,6],[6,7,6])]==[0,0,8]
assert 8*4*pow(11,-1,13)%13==10
# a=b=2/C, C=11, solve for Q^2/z^10, QDelta/z^10, 13/z^8.
A=nmod_mat([[6,6,2*15*6],[4,7,2*12*6],[12,6,2*11*6]],13)
v=A.inv()*nmod_mat([[0],[0],[10]],13)
assert [int(g)for g in v.entries()]==[7,12,5]
print('ramification residues',v.entries())


