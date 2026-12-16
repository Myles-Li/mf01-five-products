"""The extra simple-root direction with c=0 outside the special AP locus."""
from verify_even27 import tail,mod,red
from verify_tail182 import six
from itertools import combinations
if not __debug__: raise RuntimeError("enable assertions")
T,R=tail(12)
h,z=T.gens()
A=[]
for j in (9,11):
 row=[]
 for i in (6,4):
  f=(R[j,i]-h**(j-7)*R[7,i])/13
  g=mod(f)
  row.append(red(f(-1,1)))
 A.append(row)
assert A==[[3,12],[1,6]]
x=(1,6,0)
for (i,j),value in zip(combinations((11,13,0,19),2),(11,1,6,11,8,11)):
 v,u,d=six(x,(3,5,7,9,i,j))
 assert d==value
 print(i,j,"delta",d)

from frob_square import determinant
for a,k in ((10,12),(11,6),(12,2)):
 T,R=tail(a)
 M=[[red(R[j,6](1,0)/13),int(mod(R[j,4]).to_dict().get((j-6,2),0)),
     red(R[j,4](1,0)/13)]for j in (7,9,11)]
 assert M==[[11,k,8],[8,k,10],[10,k,9]] and determinant(M)%13==k
print("three comparable contributions checked")

