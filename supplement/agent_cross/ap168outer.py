"""Even columns and resultant, AP infinity in the (12,14) chart."""
import sys,os,ctypes
from pathlib import Path
if not __debug__:raise RuntimeError("assertions required")
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_five.ap169jet import t,p,Poly,evalq,setup
def test():
 for z in range(7):
  q=z*z
  f=-2*z*(1+9*q)
  D=(1+q)**3-10*z*f*(1+q)
  a,_=setup(q,{i:f*(-z)**(i-7) for i in [8,10,12,14,16]})
  assert all(not int(k[6])%13 for k in a)
  assert [int(k[6])//13%13 for k in a]==[(D*j)%13 for j in (5,10,2)]
  for w,b,c0 in ((-5,8,7),(-6,9,10)):
   w1=(5 if w==-5 else -7)*pow(64,-1,p)
   h=evalq(a,w1+w1*t**4)
   D1=40*(w-1)
   assert not int(h[6]) and not int(h[10])%13
   assert int(h[10])//13%13==((w-(3+b*(q*q+2*q)))*D1-z*f*c0)*(1+q)**3%13
 q=Poly([0,1],13)
 D=(1+q)*(1+9*q+12*q*q)
 e0=1+q;f0=-1-9*q
 A=f0+e0;B=q*q*(f0+8*e0);E=q**3*(f0+2*e0);N=q**4*(f0+3*e0)
 assert D.gcd((A+5*B+6*E)*(A+7*B+8*E))==q+1
 assert 12*A+8*B+7*E==8*q*(1+q)*(1+6*q+2*q*q)
 for w,b,c0,k,l,v in ((-5,8,7,[3,10,3,3],[12,6,5,0],11*q+2),(-6,9,10,[9,10,1,8],[1,7,8,0],12*q+1)):
  beta=w*D-((w-(3+b*(q*q+2*q)))+2*q*(1+9*q)*c0/(40*(w-1)))*(1+q)**3
  r=sum((i*D+j*(beta-3*D))*t0 for i,j,t0 in zip(k,l,[A,B,E,N]))
  assert r%(1+6*q+2*q*q)==v and v.gcd(1+6*q+2*q*q)==1
  print("w",w,"remainder",v)
if __name__=='__main__':test()
