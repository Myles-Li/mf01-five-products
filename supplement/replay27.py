"""Replay of the high-six equations and the last determinant for the three ordinary charts.
Run in MF-01 with python-flint. Reduction to these charts must be checked separately.
"""
import argparse,os,sys,subprocess,tempfile,shutil
from pathlib import Path
import audit_elimination27 as a
if not __debug__:raise RuntimeError("enable assertions")
ROOT=Path(__file__).resolve().parent
DIR={1:'agent_gate',2:'agent_cross/q4',3:'agent_cross/q4_170'}
SCORE={1:180,2:176,3:170}
FIX={1:(0,2,4,6,8,10,11,12),2:(0,2,7,8,9,10,12),3:tuple(range(13))}
CPP={1:('present180','poly180','all180'),2:('present','polymat','checkall'),3:('present','polymat','checkall')}
DEF={1:1,2:1,3:6}
def runner(args,cwd=ROOT):
 opt={}
 if os.name=='nt':opt['creationflags']=subprocess.BELOW_NORMAL_PRIORITY_CLASS
 print('running',*args,flush=True)
 subprocess.run(args,cwd=cwd,check=True,**opt)
def py(*args):
 runner([sys.executable,'-B',*map(str,args)])
def terminal(k):
 base=ROOT/DIR[k]
 src=base/'final.coeff'
 assert src.stat().st_size==12*{1:26647,2:31160,3:29767}[k]
 d0,d,H,C=a.data(src)
 assert d0 and int(d0[0])
 m=d0
 for h in H:m=a.away(m,h)
 den=d0//m
 assert den*m==d0
 for t in FIX[k]:den=a.away(den,a.X+DEF[k]-t)
 assert den.degree()==0,'exceptional support not covered'
 if m.degree()>0:
  coords=[]
  for h,c in zip(H,C):
   f,b,_=h.xgcd(m);assert f==a.I
   val=b*c%m
   assert not (val*h-c)%m
   coords.append(val)
  residual=a.polynomial_check(k,a.X,m,coords,True)
  for t in FIX[k]:residual=a.away(residual,a.X+DEF[k]-t)
  assert residual.degree()==0
 print(SCORE[k],"terminal substitution passed",d0.degree(),m.degree(),flush=True)
def full(k):
 # Isolate the rebuilt .bin files from those under investigation.
 sub=Path(DIR[k])
 source=ROOT/sub
 stem=CPP[k]
 temp=ROOT/'tmp'
 temp.mkdir(exist_ok=True)
 with tempfile.TemporaryDirectory(prefix='verify27_',dir=temp)as folder:
  cwd=Path(folder)
  dest=cwd/sub
  dest.mkdir(parents=True,exist_ok=True)
  for name in ('six.txt','relative.txt','final.coeff','path_'+str(DEF[k])+'.txt'):
   shutil.copyfile(source/name,dest/name)
  for name in stem:
   exe=cwd/(name+('.exe'if os.name=='nt'else ''))
   if os.name=='nt':
    args=['cl.exe','/nologo','/O2','/EHsc','/std:c++17','/arch:AVX2','/D_CRT_SECURE_NO_WARNINGS','/Fe:'+str(exe),str(source/(name+'.cpp'))]
   else:
    args=['g++','-O3','-std=c++17','-mavx2',str(source/(name+'.cpp')),'-o',str(exe)]
   runner(args,cwd)
   runner([str(exe)]+([str((49,51,49)[k-1])]if name==stem[0] else []),cwd)
  print(SCORE[k],"rebuilt and checked all columns",flush=True)
def check(k,mode):
 terminal(k)
 if mode=='terminal':return
 py('audit_42_high.py',k)
 if k!=1:py(Path(DIR[k])/'verify.py')
 py(f'verify_fixed_t{SCORE[k]}.py')
 if mode=='full':full(k)
if __name__=='__main__':
 args=argparse.ArgumentParser(description=__doc__)
 args.add_argument('mode',choices=('full','ends','terminal'))
 args.add_argument('cases',type=int,nargs='*')
 opt=args.parse_args()
 if os.name=='nt':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in opt.cases or [1,2,3]:check(k,opt.mode)
 print('Checks passed for mode',opt.mode)
 if opt.mode!='full':print("Full polynomial membership checks omitted in this mode.")

