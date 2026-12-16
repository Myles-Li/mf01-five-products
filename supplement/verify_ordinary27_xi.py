"""Rule out infinity simultaneously on the three ordinary charts.
Use 'run' to rebuild all logs with previously compiled down13/downcross13.
"""
from pathlib import Path
import subprocess,sys
from verify_ordinary27_zero import data_gen,write13,wt
from verify_ordinary27_five import direct
if not __debug__:raise RuntimeError("enable assertions")
def run(k,refresh):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 assert direct(T,k)[:6]==list(F.values())
 # Both executions below use only the original six high rows, plus b.
 for tag,exe,cap in (("main","down13",43),("cross","downcross13",43)):
  eq=[*F.values(),b]
  if tag=="main":eq=[x.subs({2:0})for x in eq[:-1]]+[b]
  pref=f"tmp/xiinf_{k}_"+("raw" if tag=="cross" else "six")
  f=Path(pref+".txt")
  ref=f.read_bytes()if f.exists()else None
  write13(str(f),eq,wt)
  if ref is not None:assert f.read_bytes()==ref
  log=Path(pref+f"_{cap}_{exe}.log")
  if refresh:
   arg=["tmp/"+exe+".exe",str(f),"6",str(cap),"1","123456","7","eg:0605600"]
   log.write_text(subprocess.check_output(arg,text=True),encoding="ascii")
  lines=log.read_text(encoding="ascii").splitlines()
  print(k,exe,*[int(v.split()[3])for v in lines if v.startswith("pass ")], lines[-1],flush=True)
  assert lines[-1]==("zero monomial exponents z,e,g 32 0 1","zero monomial exponents z,e,g 5 1 1","variable 5 unit at weight 5")[k-1]
if __name__=="__main__":
 assert sys.argv[1:]in ([],["run"])
 for k in (1,2,3):run(k,len(sys.argv)>1)

