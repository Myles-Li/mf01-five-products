"""170: use two homogeneous base parameters b and T=M-(a-2z)^5.
All rank inputs are exact forms modulo 13, over arbitrary extensions.
From MF-01 with tmp/deps on PYTHONPATH. Keep assertions enabled.
"""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.module170 import (T,z,a,b,c,d,e,g,nil,one,wt,M5,U,sig,K2,F,L,psi,
    P9,P17,P18,P19,P20,P21,Ppsi,B8,theta,take,wmax,sub)
from flint import nmod_mat
if not __debug__: raise RuntimeError("enable assertions")

def terms(n):
 return [(i,j)for j in range(n//3+1)for i in range((n-3*j)//2+1)]

def recast(p,r):
 # Replace 1 by M wherever setting M=1 lowered the weight. Use slot e for M.
 data={}
 for m,v in p.to_dict().items():
  u=r-sum(k*x for k,x in zip(m,wt))
  assert u>=0 and u%5==0 and m[5]==0
  o=m[:5]+(u//5,m[6])
  assert o not in data
  data[o]=v
 return T.from_dict(data)

def rows():
 # First construction: put M in the sixth slot and substitute e in the original equations.
 # Second construction: homogenize the old M=1 rows. The two constructions must agree.
 E=e+(e-M5)/11
 old=(z,a,b,c,d,E,g)
 assert M5.compose(*old)==e
 raw=[F[9],F[17]-K2*g*F[9],F[18],F[19]+(z+3*a)*F[18]/8,L[0],F[21],psi,F[25]]
 p9,p17,p18,p19,p20,p21,ppsi,p25=[p.compose(*old)for p in raw]
 rb=p21-take(p21,0,3)*p18/8-d*p17/3-5*d**3*p9
 t=g*p19+sig*d*p18/2+10*d*d*p17-d**4*p9
 rt=t-take(t,2,2)*p20/9
 eq=[p9,p17,p18,p19,p20,p21,ppsi,p25,rb,rt]
 wr=[9,17,18,19,20,21,21,25,21,25]
 old_eq=[P9,P17,P18,P19,P20,P21,Ppsi,sub(F[25]),B8,theta]
 assert eq==[recast(p,r)for p,r in zip(old_eq,wr)]
 assert [wmax(p)for p in eq]==[3,7,9,8,10,9,9,11,8,10]
 assert p9==U*g+take(p9,1,0)*d+take(p9,0,0)
 assert take(p19,4,0)==-sig
 assert all(i+j<4 or (i,j)==(4,0)for i,j in [(m[4],m[6])for m in p19.monoms()])
 return list(zip(wr,eq))

def c_head(eq):
 pure=terms(10)
 assert len(pure)==14
 p9,p17,p18,p19,p20,p21,ppsi,p25,rb,rt=[p for r,p in eq]
 q=[(9+4*i+6*j,p9*d**i*g**j)for i,j in terms(7)]
 q+=[(17,p17),(18,p18),(19,p19),(20,p20),(21,d*p17),(25,d*rb)]
 assert len(q)==14 and all(wmax(p)<=10 for r,p in q)
 assert sum(r for r,p in q)-sum(4*i+6*j for i,j in pure)==84
 coords=(nil,nil,nil,one,d,nil,g)
 mat=[]
 for r,p in q:
  p=p.compose(*coords)
  mat.append([int(take(p,i,j)(0,0,0,0,0,0,0)) for i,j in pure])
 assert int(nmod_mat(mat,13).det())==10
 print("14 rows, determinant leading term 10*c^28.")

def prepare(eq,limit=13):
 # Specialization b=T=0, s=1: a=1+2z, M=s^5=1.
 # The exponent of s is recovered uniquely from each row weight.
 ms=terms(limit)
 wc=[4*i+6*j for i,j in ms]
 gen=[]
 for r,p in eq:
  f=p.compose(z,one+2*z,nil,c,d,one,g)
  for i,j in terms(limit-wmax(p)):
   u=r+4*i+6*j
   row=[]
   for m,val in f.to_dict().items():
    h=ms.index((i+m[4],j+m[6]))
    assert m[1]==m[2]==m[5]==0 and m[0]+3*m[3]+wc[h]<=u
    row.append((m[0],m[3],h,int(val)))
   gen.append((u,row))
 assert len(ms)==21 and len(gen)==51
 return wc,gen

def write(wc,gen):
 src=here/'base170.txt'
 out=[f"{len(wc)} {len(gen)}"," ".join(map(str,wc))]
 for r,row in gen:
  out.append(f"{r} {len(row)}")
  out.extend(" ".join(map(str,t))for t in row)
 body="\n".join(out)+"\n"
 if src.exists():assert src.read_text(encoding="ascii")==body
 else:src.write_text(body,encoding="ascii")
 return src

def slice2(wc,gen):
 # Independently specialize s to 0, so a=2z as well as b=M=0.
 dims=[]
 for n in range(33):
  cols=[(k,j)for j,w in enumerate(wc)for k in range((n-w)//3+1)]
  cid={t:i for i,t in enumerate(cols)}
  rows=[(k,r,row)for r,row in gen for k in range((n-r)//3+1)]
  m=nmod_mat(len(rows),len(cols),13)
  for i,(k,r,row)in enumerate(rows):
   for x,y,j,t in row:
    if x+3*y+wc[j]==r:m[i,cid[k+y,j]]=t
  dims.append(len(cols)-m.rank())
 assert sum(dims)==404 and dims[-3:]==[0,0,0]
 print("Two variables z,c:",dims,"total",sum(dims))

hist=[1,2,3,5,8,11,16,22,29,37,47,58,72,87,104,123,145,167,192,218,
      245,270,297,322,346,365,383,395,403,404,402,394,381,365,345,320,
      292,260,223,183,139,90,38,0,0,0]
def check(hist_in):
 assert hist==hist_in and sum(hist_in)==8209
 print("Three variables z,s,c:",hist_in,"total",sum(hist_in))
 print("modulo 5 and 2",[[sum(hist[i::k])for i in range(k)]for k in (5,2)])
def cpp(src,rerun=False,rev=False):
 out=here/("base170_reverse.log"if rev else "base170.log")
 if rerun:
  data=subprocess.check_output([str(here/'base170.exe'),str(src)]+(['reverse'] if rev else []),text=True)
  out.write_text(data,encoding="ascii")
 else:data=out.read_text(encoding='ascii')
 lines=[list(map(int,line.split()))for line in data.splitlines()[1:47]]
 assert all(n==i and cols-rank==h for i,(n,cols,rank,h) in enumerate(lines))
 check([v[-1]for v in lines])

if __name__=="__main__":
 eq=rows()
 c_head(eq)
 wc,gen=prepare(eq)
 src=write(wc,gen)
 slice2(wc,gen)
 cpp(src,"--rerun" in sys.argv,"--reverse" in sys.argv)

