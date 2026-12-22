"""Rebuild all generated Lean files and witnesses in a fresh temporary tree.
Requires Python, python-flint and the original v1.1 supplement. Never overwrites
the delivered inputs, and does not substitute for check.sh.
"""
from hashlib import sha256
from pathlib import Path
import os, shutil, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
BASE = Path(sys.argv[1] if len(sys.argv)>1 else HERE.parents[1]/'supplement').resolve()
if not (BASE/'verify_fixed_t176.py').is_file():
    raise SystemExit("Pass the path of the v1.1 supplement directory.")
if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
def digest(p):
    return sha256(p.read_bytes()).hexdigest()

env=dict(os.environ, MF01_BASE=str(BASE), OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',
         OPENBLAS_NUM_THREADS='1', PYTHONUTF8='1')
env.pop('MF01_SLICE', None)
with tempfile.TemporaryDirectory(dir=HERE/'work') as wd:
    tmp=Path(wd)
    for f in HERE.glob('*.py'):
        if f.stem in ('build','system','bridge','corner','point','negative',
                      'slice','denoms','general','terminal'):
            shutil.copyfile(f,tmp/f.name)
    def run(stem,**settings):
        subprocess.run([sys.executable,'-B',stem+'.py'],check=True,cwd=tmp,env=dict(env,**settings))
    for name in ('system','bridge','build','corner','point','negative','slice',
                 'denoms','general','terminal'):
        run(name)
    for name in ('system','bridge'):
        run(name,MF01_SLICE='2')
    generated = {p.relative_to(tmp) for p in tmp.rglob('*') if p.suffix in ('.lean','.spr','.vec')}
    expected = {Path('Case'+str(t)+'.lean') for t in [0,2,7,8,9,10,12]}
    expected |= {Path(stem+'.lean') for stem in
                 ('System176','Rows176','Corner','Point7','Last7','Negative',
                  'SliceSystem','SliceRows','SliceData','Denominators','General','Data176','Terminal')}
    for pattern in ('work/*.spr','work/*.vec'):
        expected |= {p.relative_to(HERE) for p in HERE.glob(pattern)}
    if generated != expected:
        raise ValueError(f"Unexpected or missing files: {generated ^ expected}")
    for name in sorted(generated):
        if digest(tmp/name) != digest(HERE/name):
            raise ValueError(f"Mismatch in {name}")
    print(f"Matched {len(generated)} generated files byte for byte.")
