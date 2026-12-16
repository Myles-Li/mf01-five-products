"""Verify T=0,2,10 after normalization a=1, using only D and v."""
from verify_a0_169 import verify,image,sys
for t in (0,2,10):
    print('T',t,flush=True)
    mode='t'+str(t)
    if '--reuse' not in sys.argv[1:]:image(mode,8,113)
    verify(mode,8)
