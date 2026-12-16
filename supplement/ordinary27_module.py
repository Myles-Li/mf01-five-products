"""The 12 by 7 matrix of ORDINARY27_MODULE, including the last generator change."""
from verify_ordinary27_zero import data_gen,wt,root
from verify_ordinary27_module import linear
from flint import nmod_mat
if not __debug__: raise RuntimeError("enable assertions")
cols=(16,0,4,4,8,8,8)
weights=(26,30,30,27,31,31,29,33,33,24,28,28)

def raw(k):
 T,F,L,j,h,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 H=root(P,16); C=root(H,8)
 cb=C[1]/2; p=(C[2]-cb**2)/2
 r,_,s,t=L
 A=sum((3*i-44)*P[i]*H[22-i]/4 for i in range(7,k+7))
 assert not A%z**2
 A=A//z**2
 D=2*t-cb*s
 U=[2*s-2*r*p,2*t+2*cb*s-r*C[3],p*D-2*cb**2*t-r*(C[5]-cb*C[4])]
 V=[0*z,0*z,z**2*D]
 rows=linear(r,A,j,h,U,V)
 rows=[[v+0*z for v in rr]for rr in rows]
 for row,deg in zip(rows,weights,strict=True):
  for f,w in zip(row,cols,strict=True):
   assert all(sum(a*b for a,b in zip(m,wt))+w==deg for m in f.monoms())
 return T,F,rows
def verify(k):
 T,F,M=raw(k)
 seeds=[[(7,5,2,1,6,2)],[(1,10,12,9,7,8)],[(2,8,11,6,0,7),(10,10,4,7,12,0)]][k-1]
 for seed in seeds:
  for z in range(1,13):
   pt=[z]+[x*pow(z,i,13)%13 for i,x in enumerate(seed,1)]
   assert not any(f(*pt) for f in F.values())
   A=nmod_mat([[int(u(*pt)) for u in row]for row in M],13)
   assert A.rank()==7
 print('k',k,'terms',sum(len(f)for row in M for f in row),'rank 7 tests',len(seeds)*12)
if __name__=='__main__':
 for k in range(1,4):verify(k)
