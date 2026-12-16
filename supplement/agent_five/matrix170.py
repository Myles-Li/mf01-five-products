"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.base170 import *
eq=rows()
def weight(m):
 k,i,l,j=m
 return 3*k+4*i+5*l+6*j
def rankkey(m):return (weight(m),m[3],m[1],m[2],m[0])
def cut(p):
 out={}
 for m,x in p.to_dict().items():
  out.setdefault(m[3:],{})[m[:3]+(0,0,0,0)]=x
 return {m:T.from_dict(s) for m,s in out.items()}
def plus(s,m):return tuple(i+j for i,j in zip(s,m))
def subtract(row,rhs,fac):
 for t,x in rhs.items():row[t]=row.get(t,nil)-x*fac
def clean(row):return {m:x for m,x in row.items()if x}
def reduce_dict(row,rules):
 for m in sorted((m for m in row if m in rules),key=rankkey,reverse=True):
  v=row.pop(m)
  if v:subtract(row,rules[m],v)
 return clean(row)
def build(limit=12,stop=34):
 ms=terms(limit)
 rules={};bvec=[];hist=[];rem=[]
 eq1=[(r,wmax(p),cut(p))for r,p in eq]
 for n in range(stop+1):
  cols=sorted([(u,i,(n-4*i-6*j-3*u)//5,j) for i,j in ms for u in range((n-4*i-6*j)//3+1)if (n-4*i-6*j-3*u)%5==0],key=rankkey,reverse=True)
  this={}
  for r,w,p in eq1:
   for i,j in terms(limit-w):
    t=n-r-4*i-6*j
    for u in range(t//3+1):
     if (t-3*u)%5:continue
     factor=(u,i,(t-3*u)//5,j)
     row=reduce_dict({plus(factor,m):x for m,x in p.items()},rules)
     for m in cols:
      x=row.pop(m,nil)
      if not x:continue
      assert x.is_constant()
      if m in this:
       subtract(row,this[m],x)
      else:
       this[m]={m0:v/x for m0,v in row.items()if v}
       break
     else:
      p0=clean(row)
      if p0:rem.append((n,p0))
  for m in reversed(cols):
   if m in this:rules[m]=reduce_dict(this[m],rules)
  spare=[m for m in cols if m not in rules]
  bvec.extend(spare);hist.append(len(spare))
 assert all(m in bvec for v in rules.values()for m in v)
 assert all(m in bvec for n,v in rem for m in v)
 return bvec,rules,rem,hist

from agent_five.cut170 import W,h,fn,Z,U,M,K,delta,conv,V,chi,j,eta,degree
from agent_five.module170 import M5,sub
from pathlib import Path
def normalized():
 ee=e+(1-M5)/11
 assert ee.derivative(5)==0
 forms=[sub(F[i])for i in [9,17,18,19,21,25]]+[sub(L[0]),sub(psi),sub(chi)]
 return ee,forms
def extra():
 Falt=[x*M[4] for x in U];Falt[3]=-conv(M,U,7)
 fn2=[M[4]*z**11*2*(3-i)*h[i]+conv(Z,Falt,i)for i in range(7)]
 D22=sum((3*i-44)*W[i]*h[22-i]for i in range(7,10))
 assert not D22%(z*z)
 A23=g*fn[3]-delta*(D22//(z*z))
 A24=g*fn2[3]-M[4]*(D22//(z*z))
 # Only add the weight-25 consequence after exact division by z.
 old=len(eq)
 try:
  for n,p in [(23,A23),(24,A24)]:
   eq.append((n,p.compose(z,a,b,c,d,e+(e-M5)/11,g)))
  _,rules,rems,_=build(13,26)
  pv=reduce_dict(cut(c*eq[10][1]),rules)
  assert (26,pv)in rems
  q0=sum((v*c**k*d**i*e**l*g**r for (k,i,l,r),v in pv.items()),nil)
  q25,rem=divmod(q0,z)
  assert not rem and q25.compose(nil,nil,nil,c,d,e,g)
 finally:del eq[old:]
 x35=conv(V,fn2,20)
 phi=j[0]*eta[1]-j[1]*eta[0]
 assert [degree(x)for x in (A23,A24,q25,x35,phi)]==[23,24,25,35,37]
 return [sub(A23),sub(A24),q25.compose(z,a,b,c,d,one,g),sub(x35),sub(phi)]
def split(p):
    # Slots c,g are t,u; the four parameter slots are z,a,b,d.
    pairs={}
    for m,v in p.to_dict().items():
        assert not m[5]
        key=m[3],m[6]
        k=(m[0],m[1],m[2],0,m[4],0,0)
        pairs.setdefault(key,{})[k]=int(v)
    return {k:T.from_dict(mp)for k,mp in pairs.items()}

def prepare():
    ee,raw=normalized()
    theta=raw[0].derivative(6)
    assert theta.derivative(3)==2
    cc=c-theta.subs({'c':0})/2
    cc0=(z,a,b,cc,d,nil,g)
    r=raw[0].compose(*cc0)/2-c*g
    assert not r.derivative(6) and split(r)[(3,0)]==10
    rho=r.subs({'c':0})
    assert not (r-rho)%c
    gg=g-(r-rho)//c
    args=(z,a,b,cc,d,nil,gg)
    assert raw[0].compose(*args)==2*(c*g+rho)
    rel=split(raw[2].compose(*args)/8)
    def add(r,ij,v):
        p=r.get(ij,nil)+v
        if p:r[ij]=p
        elif ij in r:del r[ij]
    def mixed(r):
        tmp={}
        for (i,j),v in r.items():
            m=min(i,j)
            add(tmp,(i-m,j-m),v*(-rho)**m)
        return tmp
    def poly(r):return sum((v*c**i*g**j for (i,j),v in r.items()),nil)
    rel=mixed(rel)
    assert rel[(0,3)]==1 and rel[(6,0)]==7
    assert all(i+2*j<=6 and i*j==0 for i,j in rel)
    # u^3+alpha u^2+beta u+V(t), V_6=4/8=7.
    aux=mixed({(i+1,j):v for (i,j),v in rel.items()})
    assert aux[(7,0)]==7
    assert not (poly(aux)-c*poly(rel))%(c*g+rho)
    rel3={ij:-v for ij,v in rel.items() if ij!=(0,3)}
    rel7={ij:-v/7 for ij,v in aux.items() if ij!=(7,0)}
    basis=[(i,0)for i in range(7)]+[(0,1),(0,2)]
    def reduce_pairs(r):
        r=mixed(r)
        while True:
            piv=max((ij for ij in r if ij not in basis),key=lambda ij:(ij[0]+2*ij[1],ij[1]),default=None)
            if piv is None:break
            value=r.pop(piv)
            i,j=piv
            if j>=3:j-=3;rep=rel3
            else:assert i>=7;i-=7;rep=rel7
            for (x,y),v in rep.items():
                k,l=x+i,y+j
                m=min(k,l)
                add(r,(k-m,l-m),value*v*(-rho)**m)
        return [r.get(ij,nil)for ij in basis]
    def matmul(U,v):
        return [sum((col[i]*v[j]for j,col in enumerate(U) if v[j] and col[i]),nil) for i in range(9)]
    ct=[reduce_pairs({(i+1,j):one})for i,j in basis]
    cu=[reduce_pairs({(i,j+1):one})for i,j in basis]
    for i in range(9):
        assert matmul(ct,cu[i])==matmul(cu,ct[i])==[-rho if i==j else nil for j in range(9)]
    def makeblock(pol):
        val=reduce_pairs(split(pol.compose(*args)))
        block=[val]
        for i in range(6):block.append(matmul(ct,block[-1]))
        block.append(matmul(cu,val))
        block.append(matmul(cu,block[-1]))
        return block
    def matrix():
        for i in (1,3,4,5,6,7,8):yield makeblock(raw[i])
    return ee,args,ct,cu,matrix,makeblock
weights=(0,3,6,9,12,15,18,6,12)
blocks=(17,19,21,25,20,21,34,23,24,25,35,37)
def matrices():
 ee,args,ct,cu,matrix,make=prepare()
 yield from matrix()
 for p in extra():yield make(p)
def export():
 with (here/'global170.txt').open('w',encoding='ascii')as f:
  print(70,9,9*len(blocks),file=f)
  print(*weights,file=f)
  for w,blk in zip(blocks,matrices()):
   print('block',w,sum(len(x)for row in blk for x in row),flush=True)
   for h0,row in zip(weights,blk):
    n=w+h0
    print(n,sum(map(len,row)),file=f)
    for i,x in enumerate(row):
     for m,v in x.to_dict().items():
      assert not(m[3] or m[5] or m[6])
      s=n-weights[i]-m[0]-m[1]-2*m[2]-4*m[4]
      assert s>=0 and s%5==0
      print(i,m[1],m[2],m[4],s//5,int(v),file=f)
if __name__=='__main__':export()
