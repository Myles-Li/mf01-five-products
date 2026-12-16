"""Repeat all finite square-family exact arithmetic tests, keeping old logs read-only."""
from pathlib import Path
from subprocess import run,PIPE
import sys,os
if not __debug__:raise RuntimeError('enable assertions')
folder=Path(__file__).resolve().parent
names='''square168 fourth168 multiple168 triple168 triple168_ideal triple168_pure
pair168_10 pair168_diff pair168_centers pair168_same pair168_zero
pair168_12 pair168_12_even pair168_double pair168_inner pair168_pure'''.split()
def logged(path):
    data=path.read_bytes()
    return data.decode('utf-16' if data.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()
for name in names:
    proc=run([sys.executable,'-B',str(folder/(name+'.py'))],check=True,stdout=PIPE,
             env=dict(os.environ, PYTHONIOENCODING='utf-8',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1'))
    new=proc.stdout.decode('utf-8').splitlines()
    old=logged(folder/(name+'.log'))
    if new!=old:
        from difflib import unified_diff
        print('\n'.join(unified_diff(old,new,fromfile='log',tofile='new')))
        raise ValueError(f'changed output from {name}')
    print(name,len(new),'lines checked',flush=True)
print(len(names),'runs passed')
