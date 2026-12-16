"""170-point B=0 chart for both quotient types over any extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.cut170 import *
K0=prod(I,V,7)
D6=6*K0[6]+W[1]*K0[5]
D7=6*V[6]+W[1]*V[5]
alpha=[nil]*8
for i in range(3,8):
 x=2*(i-3)*g*z**13*h[i]+sum(((3*j-2*i-38)*W[j]*h[19+i-j]for j in range(i+3,10)),nil)
 assert not x%(z*z)
 alpha[i]=x//(z*z)
P23=-conv(K0,alpha,7)
P24=-conv(V,alpha,7)
assert degree(D6)==5 and degree(P23)==23 and degree(P24)==24 and D6//e==8
def normalized():
 ee=e-(D6-(10*W[1]**2+W[2])*F[9].derivative(6))/8
 assert not ee.derivative(5)
 args=(z,a,b,c,d,ee,g)
 return ee,[p.compose(*args)for p in [F[i]for i in [9,17,18,19,21,25]]+[D7*P23-D6*P24]]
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
        for i in (1,3,4,5,6):yield makeblock(raw[i])
    return ee,args,ct,cu,matrix,makeblock
weights=(0,3,6,9,12,15,18,6,12)

blocks=(17,19,21,25,29)
def export():
 ee,args,ct,cu,matrix,make=prepare()
 with (here/'B5edge.txt').open('w',encoding='ascii')as f:
  print(90,9,9*len(blocks),file=f)
  print(*weights,file=f)
  for w,blk in zip(blocks,matrix()):
   print('block',w,sum(len(x)for row in blk for x in row),flush=True)
   for h0,row in zip(weights,blk):
    n=w+h0
    print(n,sum(map(len,row)),file=f)
    for i,x in enumerate(row):
     for m,v in x.to_dict().items():
      assert not(m[3] or m[5] or m[6])
      assert n-weights[i]==m[0]+m[1]+2*m[2]+4*m[4]
      print(i,m[1],m[2],m[4],0,int(v),file=f)
 with (here/'B5targets.txt').open('w',encoding='ascii')as f:
  print(4,file=f)
  for i in range(1,5):
   row=make(g**i)[0]
   print(6*i,sum(map(len,row)),file=f)
   for k,x in enumerate(row):
    for m,v in x.to_dict().items():
     assert 6*i-weights[k]==m[0]+m[1]+2*m[2]+4*m[4]
     print(m[1],m[2],m[4],k,int(v),file=f)
if __name__=='__main__':export()
