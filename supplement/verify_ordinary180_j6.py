"""Verify that J_6 must be a unit on the ordinary 180 chart."""
import subprocess
from verify_ordinary27_zero import data_gen,write13,wt
if not __debug__:raise RuntimeError("enable assertions")
def inputs():
 T,F,L,J,E,q,P=data_gen(1)
 return list(F.values())+[J[0]]
def check():
 path='tmp/oneJ1.txt'
 write13(path,inputs(),wt)
 order="0605600"
 lines=subprocess.check_output(["tmp/down13.exe",path,"6","42","1","123456",str(len(order)),"eg:"+order],text=True).splitlines()
 for l in lines:print(l,flush=True)
 assert lines[-1]=="zero monomial exponents z,e,g 0 0 1"
 print("J6 cannot vanish")
if __name__=='__main__':check()
