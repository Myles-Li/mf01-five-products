"""Check the rank of the first two columns in ORDINARY180_JOINT, and D3 for k=1."""
from verify_ordinary180_pivot import short,write13,wt
from agent_cross.audit_d3 import moments
from pathlib import Path
import subprocess
if not __debug__:raise RuntimeError("enable assertions")

def run13(name,eq,limit,added,reference):
 path='tmp/'+name+'.txt'
 write13(path,eq,wt)
 assert Path(path).read_bytes()==Path(reference).read_bytes()
 out=subprocess.check_output(['tmp/pair13.exe',path,'6',str(limit),'1','123456','7','eg:0605600'],text=True).splitlines()
 print(name,*out[-2:],sep='\n',flush=True)
 assert out[-1]=='variable 6 unit at weight 6'
 assert out[-2].startswith('pass 0 new '+str(added)+' ')

if __name__=='__main__':
 T,F,L,J,E,q,P,h,B,V,rows=short()
 K=[u[0]-u[4]*2*h[5]for u in rows]
 assert not K[0]
 run13('intercept180',list(F.values())+K[1:],38,1815,'tmp/st0.txt')
 (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,A,D)=moments(1)
 run13('mom180',list(F.values())+[D[4]],44,1869,'agent_cross/d3k1.txt')

