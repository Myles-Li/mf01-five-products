"""Export the homogeneous p=0 specialization for the alpha solver."""
from pathlib import Path
import sys,subprocess,os
def prepare():
 src=Path('agent_gate')
 w=(0,3,6,9,12,15,18,6,12)
 for is_goal in (False,True):
  file='six.txt'if is_goal else 'relative.txt'
  dest='tmp/p0g180.txt' if is_goal else 'tmp/p0h180.txt'
  with (src/file).open()as f, Path(dest).open('w')as out:
   if is_goal:print(6,file=out)
   else:
    assert list(map(int,f.readline().split()))==[9,36,*w]
    print(88,9,36,file=out);print(*w,file=out)
   for _ in range(6 if is_goal else 36):
    total,n=map(int,f.readline().split())
    rows=[]
    for j in range(n):
     i,z,d,e,q,c=map(int,f.readline().split())
     s=total-w[i]-z-4*d-5*e-2*q
     assert s>=0
     if s==0:rows.append((i,0,q,d,e,c))
    assert rows
    print(total,len(rows),file=out)
    for r in rows:print(*r,file=out)
   assert not f.read().strip()
if __name__=="__main__":
 prepare()
 args=["tmp/alpha176orig.exe","tmp/p0h180.txt","tmp/p0_180.cert","tmp/p0g180.txt","0","5"]
 opt={"creationflags":subprocess.BELOW_NORMAL_PRIORITY_CLASS}if os.name=="nt"else{}
 with open("tmp/p0_180.log","w")as o:subprocess.run(args,stdout=o,check=True,**opt)
 print(Path("tmp/p0_180.log").read_text()[-215:])

