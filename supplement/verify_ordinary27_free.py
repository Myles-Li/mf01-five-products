"""A finite free quotient of five high rows; check the exact special-fibre ranks."""
from verify_ordinary27_pair import top,write13,run,Path
from collections import Counter
if not __debug__:raise RuntimeError("enable assertions")

def hilbert(deg):
 h=[1]+[0]*105
 for i in (1,1,3,5,6):
  for j in range(i,len(h)):h[j]+=h[j-i]
 for i in deg:
  for j in range(len(h)-1,i-1,-1):h[j]-=h[j-i]
 return h

def check(k,rev,skip,deg):
 h=top(k,None,False)
 v=[f for i,f in enumerate(h)if i!=skip]
 if rev:
  z,a,c,e,g=v[0].context().gens()
  v=[f.compose(a,z,c,e,g)for f in reversed(v)]
 tag=f"tmp/rfree_{k}_{skip}_{int(rev)}"
 write13(tag+".txt",v,(1,1,3,5,6))
 result=run(tag+".txt",(1,3,5,6),deg,1,exe="frobrank")
 Path(tag+".log").write_text(result,encoding="ascii")
 r={int(l.split()[0]):int(l.split()[2])for l in result.splitlines()if "dim_bound" in l}
 assert set(r)==set(range(deg+1))
 return [r[i]for i in range(deg+1)]
def theory():
 H=hilbert((9,17,18,19,25))
 F=hilbert((9,17,18,19,21,25))
 assert H[:73]==H[:73][::-1]and not any(H[73:])
 assert (sum(H),max(H),sum(H[::2]),sum(H[1::2]))==(14535,479,7269,7266)
 assert F[:94]==[-x for x in F[:94][::-1]]and not any(F[94:])
 G=[max(x,0)for x in F]
 assert (sum(G),max(G),sum(G[::2]),sum(G[1::2]))==(9005,404,4504,4501)
 assert not any(G[47:])
 print("rank of the constant pivots",sum(H)-sum(G))
 for i in (0,1):
  rows=[j for j,n in enumerate(G) if j%2==i for _ in range(n)]
  cols=[93-j for j,n in enumerate(G) if j%2!=i for _ in range(n)]
  assert sorted((len(rows),len(cols)))==[4501,4504]
  assert max(rows)<min(cols)
  assert (max(cols)-min(rows))//4==23
  bound=(sum(cols[:4501])-sum(rows[:4501]))//4
  assert bound==38154
  print(i,len(rows),len(cols),"entry degree",23,"minor bound",bound)
 return H,G
if __name__=="__main__":
 H,G=theory()
 for k in (1,2,3):
  for rev in (False,True):
   assert check(k,rev,4,78)==H[:79]
   assert check(k,rev,-1,52)==G[:53]
   print("k",k,"reverse",rev,"both full profiles agree",flush=True)

