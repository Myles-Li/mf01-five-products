"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.qr81 import bv,weight,CT,MT,R
import struct
weights=[weight(m) for m in bv]
indices={m:i for i,m in enumerate(bv)}
def record(rows):
 out=bytearray()
 for i,row in enumerate(rows):
  for q,p in row.items():
   k=indices[q]
   for m,x in p.to_dict().items():
    assert all(not t for t in m[3:])
    out.extend((i,k,m[0],m[1],m[2],int(x)))
 return bytes(out)
with (here/'qr81_matrix.bin').open('wb') as f:
 f.write(bytes(weights+[n for n,v in R]))
 for mat in (CT,MT,[v for n,v in R]):
  b=record(mat)
  f.write(struct.pack('<i',len(b)))
  f.write(b)
print('Packed the previously verified polynomial rows.')

