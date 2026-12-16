"""Origin chart tau<1/24, even residue. Low-degree rank and triple checks."""
from origininner169 import *
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
def test_rank():
 (b,d,f),W,A=linear()
 K=[9,17,21]
 for extra in (['q2'],[11,13]):
  P=list(minors([W[k]for k in K+extra]))
  G=gb([a.subs({'b':0})for a in [A[18]]+P])
  assert not reducepoly(d**12,G) and not reducepoly(f**12,G)
  for label,at in [('surf',lambda g:g.compose(0*b+1,0*b,b,0*b,-(1+2*b)/7,0*b)),('double',lambda g:g.compose(0*b+1,0*b,2*b-3*b*b,0*b,b*b*(1-2*b),0*b))]:
   assert not at(A[18])
   R=gcd_all([at(t)for t in P])
   expected={('surf',1):(b+3)*(b+4)**5,('surf',2):(b+4)**3,
             ('double',1):(b+2)*(b+6)**2*(b+4)**9,('double',2):(b+4)**6}
   assert R==expected[(label,len(extra))]
   print(label,extra,R.factor())
 for c in (10,7,0):
  at=lambda g:g.subs({'b':1,'d':10,'f':c})
  for k in [9,17,21,25,'q2']:
   print(c,k,[at(g)for g in W[k]])
  if not c:
   assert at(A[18].derivative(4)) and at(A[18].derivative(2)+A[18].derivative(4)/2)==0
   for k in [21,25]:
    assert not any(at(g)for g in W[k])
    assert all(not at(W[k][2].derivative(i))for i in (2,4))
    assert all(not at(g.derivative(2)+g.derivative(4)/2)for g in W[k][:2])
   assert at(W[21][2].derivative(2).derivative(2)/2)==8
 assert W[17][2]==5*(b*b+9*d)
 assert W[21][2]==7*(b*b+9*d)**2
 print('double and isolated cases OK')
def test_triple():
 from verify_triple13 import x,P,Y,S,B,M
 from flint import nmod_mat
 s=nmod_mpoly_ctx.get(('s',),13).gens()[0];o=s*0
 p=[o]*33
 for i in range(33):p[32-i]=o+int((Y**16)[i,])
 cols=[]
 for g in [P(1,9)+P(-1,9),P(1,10)-P(-1,10),x**13*M,x**13]:
  q=[a+s*int(g[32-i,])for i,a in enumerate(p)]
  F,L,J,E,W=forms(q)
  cols.append([int(v.derivative(0)[(0,)])for v in [F[17],F[21],F[25],L[3]]])
 assert cols==[[8,12,8,2],[6,4,11,7],[11,11,7,0],[0,0,0,0]]
 T=nmod_mat(cols,13).transpose()*nmod_mat([[7],[1],[5],[0]],13)
 assert [int(x)for x in T.entries()]==[0,0,11,8]
 print('triple kernel columns',cols)
 from agent_five.triple169 import cubic,full,weight
 t,a,b,c,d=nmod_mpoly_ctx.get(('t','a','b','c','d'),13).gens()
 N=cubic(t*t*a,t**3*b,t*t*c,t**3*d)
 F,L,J,E,Q=forms(full(N))
 U=J[1]+J[0]*E[1]-10*F[9]
 R=J[2]+2*J[1]+J[0]*(E[2]+2*E[1])-10*F[9]
 assert not any(weight(t,U,i)for i in range(6))
 assert weight(t,U,6)==3*(a**3+2*b**2-c**3-2*d**2)
 assert weight(t,F[9]-U,6)==0 and weight(t,F[9]-U,5)==6*(a*b-c*d)
 assert not any(weight(t,R,i)for i in range(7))
 assert weight(t,R,7)==-(a+c)*(a*b-c*d)
 assert weight(t,R,8).subs({'b':0,'d':0})==a**4+9*a**3*c+4*a*c**3-c**4
 print('gate through weight 8 OK')
if __name__=='__main__':
 test_rank();test_triple()
