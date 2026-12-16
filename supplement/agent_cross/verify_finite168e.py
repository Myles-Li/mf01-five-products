"""New columns for the even endpoint double-root family of score 168."""
from finite169_first import *
from flint import ctx
ctx.threads=1
def exact_shift():
 F=nmod_mpoly_ctx.get(('h','z','p','c'),13)
 h,y,p,c=F.gens()
 def oddpart(P):
  # Odd part of P(h,y)/y evaluated at y^2=1+z.
  z=y
  ans=0*h
  for (i,j,k,l),v in P.terms():
   if j%2==1:ans+=int(v)*h**i*(z+1)**(j//2)*p**k*c**l
  return ans
 Y=y*y-1
 W=0*h
 for i in range(1,13):W+=(comb(13,i)//13)*Y**(13-i)*(-2*y*h+h*h)**i
 U=(y-h-1)*(Y-2*h*y+h*h)**12
 A=oddpart(W*(Y*Y+2*p*h*Y+c*h*h))+oddpart(U)*h**3*(2*c-6)
 out=[]
 for i in range(3,7):
  ans=0*h
  for (a,b,k,l),v in A.terms():
   if b!=15-i or a>i:continue
   assert a==i
   ans+=int(v)*p**k*c**l
  out.append(ans)
 print('d12,11,10,9 normalized by h^(15-index)',out)
 assert out==[0*h,12*p+24*(2*c-6),6*c+4+264*(2*c-6),8*p+1760*(2*c-6)]
 assert out[1].compose(h,y,p,-4*p-4)==2*(p+1)
 for pt,const,exp in [(-2,4,[0,11,10]),(-1,0,[0,0,6,1])]:
  assert [int(f(0,0,pt,const))for f in out[:len(exp)]]==exp
def first_derivative():
 T=nmod_mpoly_ctx.get(('a','b','c','s'),13)
 t,s,z,u=T.gens()
 (j,e,q,r,l,c),R=universal(t+2*s,s*s+2*t*s,t*s*s,u,ys=(14,13,12,11,10,9))
 A,B,C=even_pair(t,s)
 out=[e*A*(A*x-y*B)-(2*B-c*A)*(B*w-A*v)for x,y,w,v in zip(R[13],R[12],R[8],R[9])]
 H=[*R[:6],out]
 for pt,cols,k,h in [(-5,[0,1,6,2,7],3,9),(-2,[0,1,6,2,3],4,2)]:
  def val(f):return int(f(pt,-1,0,0))
  rows=[[row[i]for i in cols]+[row[k]+h*(s+1)*row[k+1]]for row in H]
  P=det([row[:5]for row in rows[:5]])
  G=[det(rows[:5]+[r])for r in rows[5:]]
  mat=[[val(f),val(f.derivative(0)),val(f.derivative(1))]for f in G]
  v=(mat[0][1]*mat[1][2]-mat[0][2]*mat[1][1])%13
  print('case',pt,'pivot',val(P),'coef',h,'matrix',mat,'det',v)
  assert val(P)!=0 and mat[0][0]==mat[1][0]==0 and v
if __name__=='__main__':
 exact_shift()
 first_derivative()

