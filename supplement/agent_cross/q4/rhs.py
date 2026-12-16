"""Six row targets. z^16 is applied by the C++ polynomial program."""
from input import *
ee,args,ct,cu,matrix,gate,make=prepare(True,1)
with (base/'six.txt').open('w')as out:
 for x in [one,z,c,d,e,g]:
  w=6+degree(x)
  val=make((g*x).compose(z,a,b,c,d,ee,g))[0]
  rows=[]
  for i,u in enumerate(val):
   raw={}
   for m,y in u.to_dict().items():
    Z,A,B,C,D,E,G=m
    assert not(C or E or G)
    H=w-weights[i]-Z-A-2*B-4*D
    assert H>=0 and not H%5
    raw[(Z,A,B,0,D,H//5,0)]=int(y)
   r=T.from_dict(raw).compose(z,one+2*z,b+3*z*z,c,d,e,g)
   for (Z,A,Q,C,D,H,G),y in r.to_dict().items():
    assert not(A or C or G)
    rows.append((i,Z,D,H,Q,int(y)))
  print(w,len(rows),file=out)
  for row in rows:print(*row,file=out)
  print('target weight',w+16,'terms before z^16',len(rows))
