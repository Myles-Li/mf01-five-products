"""Zero conditions of orders five through seven for the ordinary 180 chart."""
if not __debug__:raise RuntimeError("enable assertions")
from verify_ordinary27_zero import data_gen,wt,root,prod,write13
from frob_square import determinant
from itertools import combinations
def short():
 T,F,L,J,E,q,P=data_gen(1)
 h=root(P,16)
 B=root(h,8)
 V=prod(prod(B,B,7),B,7)
 c=B[1]/2
 rows=[]
 for n in (5,6,7):
  def col(i):return (n-2*i-6)*V[n-i]
  rows.append([2*(n-3)*h[n],col(1)+c*col(2),col(3),col(4),col(5)])
 return T,F,L,J,E,q,P,h,B,V,rows
def minor(rows,ix):
 return determinant([[r[i]for i in ix]for r in rows])
def rank_input():
 T,F,L,J,E,q,P,h,B,V,rows=short()
 return [minor(rows,ix) for ix in combinations(range(5),3)]+list(F.values())

def pivot_input():
 T,F,L,J,E,q,P,h,B,V,rows=short()
 # Use the sign matching the old basis before the last row operation.
 return list(F.values())+[-minor(rows,(2,3,4))]
def check():
 from audit_ordinary27_quad import check1
 import subprocess
 path='tmp/pivot1.txt'
 write13(path,pivot_input(),wt)
 out=subprocess.check_output(['tmp/down13.exe',path,'6','43','1','123456','7','eg:0605600'],text=True).splitlines()
 for line in out:
  if 'new ' in line or 'point at weight 6 ' in line:print(line)
 point=check1()
 assert 'point at weight 6 '+' '.join(map(str,point)) in out
 T,F,L,J,E,q,P,h,B,V,rows=short()
 assert [[int(x(1,*point))for x in row]for row in rows]==[[9,2,6,2,2],[4,11,8,5,8],[7,2,0,5,4]]
 assert int(minor(rows,(2,3,4))(1,*point))==0
 print('Nonsingular three-column system for all remaining candidates')
if __name__=='__main__':check()
