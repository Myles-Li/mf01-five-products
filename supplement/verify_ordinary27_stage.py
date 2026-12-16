"""Replay the new three-chart lemmas with one process at a time.
From MF-01 use python -B verify_ordinary27_stage.py.  The default uses the
recorded three slice logs but recomputes the small elimination runs.
Use --rerun for the six main slice runs in addition.
Earlier classification and SLOPE27 proofs are separate dependencies.
"""
from pathlib import Path
import subprocess
import sys
if not __debug__:raise RuntimeError('Enable assertions.')
base=Path(__file__).resolve().parent
def check(*args):
 print('---',*args,flush=True)
 subprocess.run([sys.executable,'-B',*args],cwd=base,check=True)
if __name__=='__main__':
 more=['--rerun'] if '--rerun' in sys.argv else []
 check('verify_ordinary27_projection.py')
 for option in ([],['--cross']):
  check('verify_ordinary27_slice.py',*more,*option)
  check('verify_ordinary27_strong.py',*option)
  check('verify_ordinary27_recover.py',*option)
 check('verify_ordinary180_arc.py')
 check('agent_cross/finite_arc.py','--cache')
 check('agent_five/edge170.py')
 check('verify_ordinary27_prime_field.py')
 check('verify_ordinary27_lift.py')
 check('verify_ordinary27_module.py')
 check('ordinary27_module.py')
 print('All new three-chart checks passed. This does not rule out isolated solutions.')

