"""Deliberately malformed input for present180.exe. No production writes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct,subprocess
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("enable assertions")
def run():
    # All true equations vanish at z=-1, in characteristic 13.
    assert (1+12)*(-1)**45%13==0 and ((-1)**45+1)%13==0
    header='9 36 0 3 6 9 12 15 18 6 12\n'
    duplicate='45 2\n0 45 0 0 0 1\n0 45 0 0 0 12\n'
    valid='45 2\n0 45 0 0 0 1\n0 0 0 0 0 1\n'
    with TemporaryDirectory(dir=here) as base:
        d=Path(base)/'agent_gate'
        d.mkdir()
        (d/'relative.txt').write_text(header+duplicate+35*valid,encoding='ascii')
        out=subprocess.run([str(here/'present180.exe'),'45'],cwd=base,capture_output=True,
                   creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS,check=False)
        if out.returncode:
            print('Malformed input rejected. Check parser version.')
            return
        with (d/'relations.bin').open('rb') as f:
            top,w,unit,n=struct.unpack('<4i',f.read(16))
            if top==45 and w==-1:
                print('Correctly found no relations.')
                return
            assert (top,w,unit)==(45,45,-1) and 0<n<10**6
            raw=f.read(n)
            assert raw==b'\x01'+bytes(n-1)
            f.seek(4+35*(12+n))
            marker,cnt,first=struct.unpack('<3i',f.read(12))
            assert marker==-1 and cnt>1 and first==0 # first basis monomial is 1
            print('False row 1=0 from duplicate z^45. All input equations vanish at z=-1.')
if __name__=='__main__':run()
