"""Run from MF-01 with python -B agent_five/testD.py and tmp/deps on PYTHONPATH."""
from pathlib import Path
import sys, subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_ordinary27_zero import data_gen, write13, wt
if not __debug__:raise RuntimeError('enable assertions')

def inputs():
 T,F,L,J,E,q,P=data_gen(1)
 a,b,c=P[1:4]
 D=10*a**3+3*a*b+2*c
 assert F[9].derivative(6)==D
 return list(F.values())+[D]

def run(n=43,variant=''):
 data='agent_five/testD.txt'
 write13(data,inputs(),wt)
 exe='tmp/down'+variant+'13.exe'
 log='agent_five/testD'+str(n)+variant+'.log'
 with open(log,'w') as out:
  subprocess.run([exe,data,'6',str(n),'1','123456','7','eg:0605600'],check=True,stdout=out,timeout=155)
 rows=Path(log).read_text().splitlines()
 print('\n'.join(rows))
 return rows[-1]

if __name__=='__main__':run(*([int(sys.argv[1])]+sys.argv[2:] if len(sys.argv)>1 else []))
