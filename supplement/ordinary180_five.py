"""The ordinary 180 chart reconstructed from five independent coefficient slots."""
if not __debug__:raise RuntimeError("enable assertions")
from verify_ordinary27_zero import root,conv,forms,nmod_mpoly_ctx

weights=(1,2,3,4,5,6,7,13)
def degree(f):
 return sum(x*y for x,y in zip(weights,f.monoms()[0]))

def universal():
 T=nmod_mpoly_ctx.get(('a','b','c','d','e','f','h','v'),13)
 *u,v=T.gens()
 W=[v**0]+u
 P=W+[0*v]*5+[-v*a for a in W]+[0*v]*12
 # Leaving out -gamma*y^19 does not affect the two truncated roots.
 F,L,J,E,q=forms(P)
 gamma=-F.pop(19)
 return T,W,F,L,J,E,q,gamma

def projected():
 T,W,F,L,J,E,q,gamma=universal()
 a,b,c,d,e,f,h,v=T.gens()
 d9=8*a*a+2*b
 num=-(F[9]-d9*h)
 H=root(W,16)
 assert num.degrees()[6:]==(0,0)
 C=H[4]
 def const(x):return x%v
 index=const(F[17])
 assert F[17]-index==C*v and F[18].derivative(7)==H[5]+a*C/2
 def eliminate_v(x):
  n=x.degrees()[7]
  return sum(const(x//v**j)*(-index)**j*C**(n-j)for j in range(n+1))
 def eliminate_h(x):
  n=x.degrees()[6]
  return sum((x//h**j%h)*num**j*d9**(n-j)for j in range(n+1))
 assert [F[i].degrees()[7]for i in (18,21,25)]==[1,1,1]
 B=[eliminate_v(F[i]) for i in (18,21,25)]
 rows=[eliminate_h(x) for x in B]
 assert [degree(x) for x in rows]==[26,31,35]
 assert all(x.degrees()[6:]==(0,0)for x in rows)
 return d9,num,C,index,rows

def reconstruct_fp(five,chart):
 # Simple arithmetic check in the prime field. The proof uses its algebraic closure.
 from audit_ordinary180_quintic import root as sqrt,conv as coeff,mul
 d9,num,C,index,rows=chart
 short=[1]+list(five)
 def value(f,h=0,v=0):return int(f(*short,h,v))
 assert value(d9)*value(C)%13
 h=value(num)*pow(value(d9),-1,13)%13
 v=-value(index,h)*pow(value(C),-1,13)%13
 assert h*v%13 and not any(value(m)for m in rows)
 W=[1]+short+[h]
 P=mul(W,[1]+[0]*12+[-v],32)
 H=sqrt(P,16)
 gamma=(P[19]-coeff(H,H,19))%13
 assert gamma
 P[19]=(P[19]-gamma)%13
 g=gamma*pow(v,-1,13)%13
 z=v # only for the prime field
 A=W[::-1]
 def ev(poly):return sum(x*z**i for i,x in enumerate(poly))%13
 A1=[i*A[i] for i in range(1,len(A))]
 A2=[i*A1[i] for i in range(1,len(A1))]
 assert ev(A)==g*z%13 and ev(A1)==g and ev(A2)
 assert all(not (coeff(H,H,i)-P[i])%13 for i in (17,18,19))
 return W,v,gamma,g,z,P

def check():
 from audit_ordinary27_quad import check1
 from audit_ordinary180_quintic import mul
 chart=projected()
 print("Three projected rows: weights, term counts",[(degree(x),len(x)) for x in chart[-1]])
 old=check1()
 Q=[1]+old[:5]
 W0=mul(Q,[1,-2,1],7);W0[6]=(W0[6]+old[5])%13
 c=W0[1]
 seed=[x*pow(c,-i,13)%13 for i,x in enumerate(W0)]
 assert seed[2:7]==[8,8,2,9,9]
 W,v,gamma,g,z,P=reconstruct_fp(seed[2:7],chart)
 assert W==seed and (v,gamma,g,z)==(8,10,11,8)
 R=Q
 for _ in range(15):R=mul(R,[1,-1],len(R))
 R+=[0]*(33-len(R))
 R[6]=(R[6]+old[5])%13;R[19]=(R[19]-2*old[5])%13
 assert P==[x*pow(c,-i,13)%13 for i,x in enumerate(R)]
 print("Independent reconstruction agrees in all 33 coefficients at the rejected point.")
if __name__=='__main__':check()
