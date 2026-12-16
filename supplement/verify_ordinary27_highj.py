"""Exclude simultaneous vanishing of J6 and J5 in all ordinary charts."""
from verify_ordinary27_zero import data_gen,wt,write13
import subprocess
if not __debug__:raise RuntimeError("enable assertions")
def inputs(k):
 T,F,L,J,E,q,P=data_gen(k)
 return list(F.values())+J[:2]
def check(k):
 path="tmp/highj"+str(k)+".txt"
 write13(path,inputs(k),wt)
 D,order=(35,"060500000")if k==1 else (37,"06065000")
 result=subprocess.check_output(["tmp/div32.exe",path,"6",str(D),"1","123456",str(len(order)),"eg:"+order],text=True).splitlines()
 for line in result:
  if 'dim_bound'not in line:print(k,line,flush=True)
 want=("zero monomial exponents z,e,g 18 0 1","variable 5 unit at weight 5","variable 5 unit at weight 5")[k-1]
 assert result[-1]==want
if __name__=='__main__':
 for k in (1,2,3):check(k)
 print('High J checks OK')

