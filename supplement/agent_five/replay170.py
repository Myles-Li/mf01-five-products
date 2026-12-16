"""Replay the checks related to the (10,17) reduction. Cache reads only."""
import subprocess,sys,os
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_sum27_local import SCRIPTS as infinite
from verify_finite27_local import SCRIPTS as finite
if not __debug__:raise RuntimeError("enable assertions")
env=dict(os.environ,OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",PYTHONOPTIMIZE="0")
skip=['verify_quartic27_curves','verify_squareeven27_lift','verify_triple27_last',
      'verify_finite27_left','verify_finite27_order12','verify_finite27_order13',
      'verify_finite27_even','audit_finite27_even','verify_finite27_last','verify_finite27_isolated']
names=list(dict.fromkeys([*infinite,*finite,'verify_finite27_equal','verify_finite27_overlap']))
opts={'creationflags':subprocess.BELOW_NORMAL_PRIORITY_CLASS}if sys.platform=='win32'else{}
for name in names:
 if name in skip:continue
 cmd=[sys.executable,'-B',name+'.py']
 if name in ('verify_frob13','verify_quartic27_split','verify_finite27_equal','verify_finite27_overlap'):cmd.append('--cache')
 if name=='verify_frob13':cmd.append('--both')
 sub=subprocess.run(cmd,cwd=here.parent,env=env,**opts)
 sub.check_returncode()
 print("PASS",name,flush=True)

