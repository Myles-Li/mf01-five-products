"""Lower bound on the generic dimension in weight 75 for p=a-2z, q=b-3z^2."""
from local import *
from lastgate import run
def lower():
 R=local()
 A=trunc(R[17],5,6)
 assert A==x**2*((2*t+8)*p**3+(t+3)*p*p*x+p*x*x+5*x**3)
 assert not trunc(R[17]-A,0,9)
 assert not trunc(R[21]-9*R[17],0,9)
 B=(5*t*t+7*t)*p**4+(12*t+1)*p**3*x+2*t*p*p*x*x+3*p*x**3+5*x**4
 assert R[25]-3*R[21]+8*R[17]==A*B
 print('G=0 jet identity mod (p,z)^12')
 f=sq(F[9]);q=nonsquare(F[9])
 assert f(1,1,1,0,0,0,0)==10 and not q%a and (q//a)(0,0,7,0,0,0,0)==11
 assert (g**3*8+6*d**3*g)==F[18].subs(dict.fromkeys(('z','a','b','c','e'),0))
 assert pow(2,-1,13)==7 and (2*3-6)%13==0 and (7*3)**2%13 != (2*7*3+3)%13
 print('Sections of the four affine families checked')
 U1=nmod_mpoly_ctx.get(tuple("zpceg"),13)
 x1,p1,c1,e1,g1=U1.gens()
 vals=[u.compose(x1,p1+2*x1,p1*p1+3*x1*x1,c1,p1**4,e1,g1)for u in F.values()]
 path=base/'top.txt'
 write13(path,vals,(1,1,3,5,6))
 s=run(str(path),(1,3,5,6),52,1,exe='frobrank')
 (base/'top.log').write_text(s)
 M={int(u.split()[0]):int(u.split()[2])for u in s.splitlines()if 'dim_bound'in u}
 assert sum(M.values())==9005 and all(M[j]==0 for j in range(47,53))
 print('delta=d-p^4 surjective from weight 47 in the generic fiber')
if __name__=='__main__':lower()

