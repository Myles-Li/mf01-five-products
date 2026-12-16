"""Full 4 by 4 system for the ordinary 180 chart."""
from ordinary27_columns import columns,combinations,determinant,wt,write13
import subprocess
if not __debug__:raise RuntimeError('enable assertions')
def small_mat_test(k):
 T,M,B,F,L,J,E,q=columns(k)
 z,a,b,c,d,e,g=T.gens()
 vals=[]
 for ix in combinations(range(5),4):
  v=determinant([[row[i]for i in ix]for row in M[:4]])
  for q in [z,e,g]:
   while v and not v%q:v=v//q
  vals.append(v)
 return list(F.values())+vals

def check():
 path="tmp/smat1.txt"
 write13(path,small_mat_test(1),wt)
 out=subprocess.check_output(["tmp/down13.exe",path,"6","43","1","123456","7","eg:0605600"],text=True).splitlines()
 for line in out:print(line,flush=True)
 assert out[-1]=="variable 5 unit at weight 35"
 print("Full endpoint matrix is nonsingular.")
if __name__=='__main__':check()
