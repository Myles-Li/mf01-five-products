"""Triple-root chart with z^4 later than 13."""
from flint import nmod_mat
from math import comb
from verify_even27 import tail,mod,red
from frob_square import determinant
if not __debug__:raise RuntimeError("enable assertions")
def tests():
 for a in (10,11,12):
  T,R=tail(a);H,Z=T.gens();h,z=mod(H).context().gens()
  # h dominates z, 2*v(z)=1. Removing q7 leaves 8-11.
  assert [red(R[j,6](1,0)/13)for j in (7,9)]==[11,8]
  assert not (mod(R[9,4])-h**2*mod(R[7,4]))%z**3
  assert mod(R[9,6])==0 and mod(R[7,6])==0
  # H=0, v(z)=1/2: the mixed part in odd i carries at least j-i powers.
  assert all(not mod(R[j,4]).subs({'h':0}) for j in (9,11,13) if a>=11)
 X=[8,8,8];V=[1,1,3];W=[0,7,5];H=[0,1,0]
 for C in (W,H):
  assert determinant([X,V,C])%13
  M=nmod_mat([X,V,C],13).transpose()
  w=M.inv()*nmod_mat(3,1,[1,0,0],13)
  v=[int(f)for f in w.entries()]
  assert all(v) and (2*v[0]+6*v[1]+(2 if C==W else 0)*v[2])%13
  print("rank and quotient correction",v)
 def P(j):return [comb(j,i)*7%13 for i in (6,5,3)]
 A=P(12);B=P(11)
 C=[(u-3*v+3*w-t)%13 for u,v,w,t in zip(P(9),P(8),P(7),P(6))]
 assert A==[7,6,6] and B==[10,10,11] and C==[10,1,7]
 for v,d in [(B,[6,11]),(C,[12,9])]:
  assert [determinant([A,v,w])%13 for w in [[9,2,9],[10,8,10]]]==d
  print("residue determinants",d)
if __name__=="__main__":tests()

