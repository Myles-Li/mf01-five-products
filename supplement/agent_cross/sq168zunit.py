"""First two equations and early terms for the deep (a,k)=(0,1) branch."""
from sq168outer import *
from flint import nmod_poly
def test():
 X=nmod_poly([0,1],13)
 H=7;z=6
 K=-X**2*sum(z**(26-2*i)*(X-H)**(2*i)/i for i in range(1,7))
 # Here 'a' in the generator list temporarily denotes U, and b=a_high^13=0.
 H=nmod_poly([0,1],169)
 image=H**13*(H-1)**13*(H**2+13*H+91)
 root=H**14
 for j in range(27,13,-1):root+=H**(j-14)*(image-root**2)[j]/2
 raw=root**2-image
 assert int(root[11])==26
 assert all(int(raw[j])==13*int(K[j])for j in range(3,13))
 F,W,L=setup(a)
 tab=[]
 for j in range(12,4,-1):
  R=F[j].subs({'b':0,'k':1}).to_dict()
  v=int(R.get((2,0,0,0),0))
  u=int(R.get((0,0,0,1),0))
  assert not R.get((1,0,0,0),0)
  tab.append([int(K[j]),u,v,(int(K[j])+11*u+4*v)%13])
 assert tab==[[11,6,0,12],[5,6,5,0],[4,6,0,5],[12,6,0,0],[1,6,0,2],[9,6,0,10],[8,6,0,9],[2,6,0,3]]
 # For the mixed-characteristic K term at W11 use the X25 input directly.
 assert ((-pow(3,-1,13)+11)*pow(2,-1,13))%13==1
 assert (5*10-2*12*3)%13==4
 print('K,U,t^2 and the forced residue at F_j, j=12..5',tab)
if __name__=='__main__':test()


