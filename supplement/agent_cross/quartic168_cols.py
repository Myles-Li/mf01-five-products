"""Inner quartic endpoint square ranks in F13."""
from flint import ctx,nmod_mpoly_ctx,nmod_mat
import sys,os,ctypes
from pathlib import Path
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.finite169 import det,gcd_all,minors
R=nmod_mpoly_ctx.get(('x','a'),13)
x,a=R.gens()
Z=x**7*(x+1)**6
def mat(S,cols):
 C=[v%S for v in cols]
 return [[(v//x**i).subs({'x':0})for v in C]for i in range(14,8,-1)]
def scalar(M):
 return nmod_mat([[int(v(0,0))for v in row]for row in M],13)
for c in [0,1]:
 w=x+c
 S=Z*w*(x+a)
 cols=[Z**2,x**13]+[S**2//w**j for j in [9-c,10-c,13]]
 M=mat(S,cols)
 assert gcd_all(minors(M))==a**(10-3*c)*(a-1)**(6+3*c)
 print('simple',c,gcd_all(minors(M)).factor())
 S=Z*w**2
 cols=[x**13]+[S**2//w**j for j in range(10-c,14)]
 A=scalar(mat(S,cols))
 assert A.rank()==5+c
 print('double',c,A.rank())
S=Z*x*(x+1)
cols=[x**13]+[S**2//x**j for j in [9,10,13]]+[S**2//(x+1)**j for j in [8,9]]
A=scalar(mat(S,cols));assert int(A.det())==12;print('both',A.det())


from math import comb
D=x*(x+a);H=sum((-a)**(11-i)*x**i for i in range(12))-2*a**12*x**12
E=D**2*sum((comb(13,i)//13)*x**i for i in range(1,13))
A=H**2
M=[]
for j in (12,11,10,9):
 M.append([(E//x**j).subs({'x':0}),a**0*(-1)**j,2*(A//x**j).subs({'x':0})-(A//x**(j+13)).subs({'x':0})])
assert gcd_all(minors(M))==(a+6)**13
print('nonzero simple',gcd_all(minors(M)).factor())
Y=x+7
N=x*x*(Y**2+a)
S=x*(Y**2+a)**7
W=lambda t: sum((comb(13,i)//13)*t**(13-i)*Y**(2*i)for i in range(1,13))
M=mat(S,[Y**26,x**13,Y**13*N,(W(3*a**0)-W(a))*N,x**13*(x+1)**12])
assert gcd_all(minors(M))==a**2*(a-3)**21 and det(M[:5])(0,5)
print('nonzero ordinary',gcd_all(minors(M)).factor(),det(M[:5]).factor())



# Exceptional simple root after recentering at 1/2, and deep square first correction.
I=x**0;D=x*(x-7);Y=x
cols=[W(3*I)*D**2,(x-7)**13*(x+7)**12,-7*x**11-2*x**12]
A=scalar([[(v//x**i).subs({'x':0})for v in cols]for i in [12,11,10,9]])
assert A.rank()==3
print('exceptional h=1/2',A)
# h_12,h_11 after dividing out the first scale in the inner D=X^2+1 case.
assert (8+7*10)%13==0 # 7/4 = 5



a0=nmod_mat([[6,6,30],[4,7,24],[12,6,22]],13).inv()*nmod_mat([[0],[0],[8]],13)
assert [int(u)for u in a0.entries()]==[3,7,11]
assert (7*4*(-1)+8+2*2-7)%13==3
assert (11*3+7*7+10*2*11-1)%13==2
print('deep X^9 leading coefficients 3,2')
# leading p,Q columns at the pure high-end fourth power
assert [comb(13,i)//13*7%13 for i in (8,7)]==[4,1]
assert (10*6**4+7*6**2+8*6+2)%13==2



