from flint import nmod_poly,nmod_mat,ctx
from pathlib import Path
from functools import lru_cache
ctx.threads=1
if not __debug__:raise RuntimeError("keep assertions")
W=(0,3,6,9,12,15,18,6,12)
def read(name,r,n0=0):
 with (Path("agent_gate")/name).open()as f:
  if n0:assert [int(x)for x in f.readline().split()]==[9,n0,*W]
  data=[]
  for j in range(r):
   w,n=map(int,f.readline().split())
   co=[]
   for _ in range(n):
    i,z,d,h,q,c=map(int,f.readline().split())
    assert 0<=i<=8 and min(z,d,h,q)>=0 and 0<c<13 and W[i]+z+4*d+5*h+2*q<=w
    co.append((i,z,d,h,q,c))
   data.append((w,co))
  assert not f.read().strip()
 return data
@lru_cache(None)
def inputs():
 return read("relative.txt",36,36),read("six.txt",6)
def proj(t,z0):
 def f(w,C):
  v={}
  for i,j,d,h,q,c in C:
   v[i,d,h]=(v.get((i,d,h),0)+c*pow(t,q,13)*pow(z0,j,13))%13
  return w,{m:x for m,x in v.items()if x}
 return [[f(*l)for l in group]for group in inputs()]
def pairs(n):
 return [(d,h)for h in range(1+n//5)for d in range(1+(n-5*h)//4)]
def assemble(t,z0,bound):
 eq,goals=proj(t,z0)
 B=[(i,d,h)for i,w in enumerate(W)for d,h in pairs(bound-w)]
 index={k:j for j,k in enumerate(B)}
 def lift(v,a,b):
  row=[0]*len(B)
  for (i,d,h),x in v.items():row[index[i,d+a,h+b]]=x
  return row
 basis=[(j,d,h)for j,(w,v)in enumerate(eq)for d,h in pairs(bound-w)]
 A=nmod_mat([lift(eq[j][1],d,h)for j,d,h in basis],13)
 G=nmod_mat([lift(v,0,0)for w,v in goals],13)
 return B,basis,A,G
def cut(t,z0,N,i0,printout=True):
 B,rows,A,G=assemble(t,z0,N)
 # Solve A^T U = G[i0] - r G[0] with r unknown.
 C=A.transpose().tolist()
 for u,row in enumerate(C):row.extend([int(G[0,u]),int(G[i0,u])])
 rr,rk=nmod_mat(C,13).rref()
 vals=[0]*(len(rows)+2)
 for i,row in enumerate(rr.tolist()[:rk]):
  j=next(l for l,a in enumerate(row)if a)
  if j==len(rows)+1:return None
  vals[j]=int(row[-1])
 const=vals[-2]
 cert=[(*m,c)for m,c in zip(rows,vals)if c]
 if printout:print(t,z0,const,len(cert),flush=True)
 return const,cert
def generate(t,z0,N,path):
 lines=[]
 for j in range(2,6):
  result=cut(t,z0,N,j)
  assert result
  val,rows=result
  for row in rows:lines.append(" ".join(map(str,[j,val,*row])))
 out="\n".join(lines)+"\n"
 if path.exists():assert out==path.read_text()
 else:path.write_text(out,encoding="ascii")
if __name__=='__main__':
 folder=Path("cert_t180")
 folder.mkdir(exist_ok=True)
 generate(11,8,46,folder/"point11_8.cert")

