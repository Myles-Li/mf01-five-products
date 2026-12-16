"""Coefficient comparisons for a small z inside the infinity square."""
from flint import nmod_poly, nmod_mat, ctx
if not __debug__: raise RuntimeError("assertions required")
ctx.threads=1
x=nmod_poly([0,1],13);y=x-1
v=sum((j+1)*(-1)**j*y**j for j in range(13))
assert v==x**11
a,b,c=y**12,y**11,y**10
def rows(seq): return [[int(f[j]) for f in seq] for j in (11,9)]
for seq in ((a,v),(a,b)):assert nmod_mat(rows(seq),13).rank()==2
for q in (-3*a+b+2*v,3*a-3*b+2*c):
 assert not q[11] and not q[9] and q[12] and q[7]
 obs=q[10]*q[7]-2*q[12]*q[5]
 assert obs
 print([int(q[j])for j in (12,10,7,5)],int(obs))
assert nmod_mat([[5,2,0],[4,0,10],[8,5,0]],13).rank()==3
