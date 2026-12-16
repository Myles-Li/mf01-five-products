from verify_square27_unit import coeff
from verify_ordinary27_zero import data_gen,forms
from flint import nmod_mat,fmpq_poly,fmpq
if not __debug__:raise RuntimeError("enable assertions")
def lift(k,pt):
 T,F,L,J,E,q,P=data_gen(k)
 assert list(F)==[9,17,18,19,21,25]
 X=nmod_mat([[int(f.derivative(i)(1,*pt))for i in range(1,7)]for f in F.values()],13)
 x=fmpq_poly([0,1])
 H=coeff(13-k,0)
 R=x**(13-k)*(x-1)**(14+k)*fmpq_poly(pt[:5][::-1]+[1])+pt[-1]*H
 def red(z,p=169):return int(z.p)*pow(int(z.q),-1,p)%p
 assert [red(R[32-j],13) for j in range(33)]==[int(f(1,*pt))for f in P]
 A=forms([R[32-j]for j in range(33)])[0]
 m=[red(f)for f in A.values()]
 assert all(not i%13 for i in m)
 b=[i//13 for i in m]
 print(k,'J det, rank, residual', X.det(),X.rank(),b)
 assert b==([4,0,10,11,10,0] if k==1 else [2,8,2,5,2,9])
 if k==1:
  assert X.det()==5 and X.rank()==6
  delta=[int(i) for i in (-X.inv()*nmod_mat([b],13).transpose()).entries()]
  assert delta==[1,7,2,4,1,8]
  print('J1 correction',delta)
  Q2=[pt[i]+13*delta[i]for i in range(6)]
  Y=x**12*(x-1)**15*fmpq_poly(Q2[:5][::-1]+[1])+Q2[-1]*H
  assert all(red(f)==0 for f in forms([Y[32-j]for j in range(33)])[0].values())
  return
 v,N=X.nullspace()
 w,M=X.transpose().nullspace()
 v=[int(v[i,0])for i in range(6)];w=[int(w[i,0])for i in range(6)]
 def d(f):return sum(x*f.derivative(j+1) for j,x in enumerate(v))
 f=sum(x*y for x,y in zip(w,F.values()))
 assert N==M==1 and X.rank()==5
 assert v==[9,4,3,3,4,1] and w==[4,5,5,1,4,1]
 assert sum(x*y for x,y in zip(b,w))%13==2
 assert int(d(d(f))(1,*pt))*7%13==5
 print('directions',v,w,'proj,quadrat',sum(x*y for x,y in zip(b,w))%13,int(d(d(f))(1,*pt))*7%13)
if __name__=='__main__':
 lift(1,[7,5,2,1,6,2])
 lift(2,[1,10,12,9,7,8])

