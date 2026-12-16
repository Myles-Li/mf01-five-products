"""Exclude d+b^2=2 on the open chart eg!=0 for each of the three scores."""
from pathlib import Path
import sys
from verify_ordinary27_zero import *
def inputs(k,t):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 return list(F.values())+[d+b*b-t*z**4]

def verify(k,degree,last,counts):
 tag='downcross13' if '--cross'in sys.argv else 'pair13'
 name=f'tmp/special{k}_2'
 file=Path(name+'.txt')
 prev=file.read_bytes() if file.exists() else None
 write13(str(file),inputs(k,2),wt)
 if prev is not None:assert file.read_bytes()==prev
 log=Path(name+'_'+tag+'.log')
 if '--rerun'in sys.argv:
  with open(log,'w') as out:
   subprocess.run(['tmp/'+tag+'.exe',str(file),'6',str(degree),'1','123456','7','eg:0605600'],stdout=out,check=True)
 lines=log.read_text().splitlines()
 assert lines[-1]==last and [int(x.split()[3])for x in lines if x.startswith('pass ')]==counts
 print('k',k,tag,counts,lines[-1],flush=True)
if __name__=='__main__':
 verify(1,43,'variable 5 unit at weight 5',[29,151,1960])
 verify(2,44,'unit at weight 44',[29,7])
 verify(3,44,'unit at weight 44',[29,40])

