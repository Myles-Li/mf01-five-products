"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.qr81_project import matrix,fullrank,mm,mod,np,ev,compress,wt
from flint import nmod_poly
import hashlib
data=(here/'qr35_jets.bin').read_bytes()
assert hashlib.sha256(data).hexdigest()=='c20671cd72d7089906da7f49e876a6ca9db0ee4c5867286888da0065983e8334'
raw=np.frombuffer(data,np.uint8).reshape((1549,449))
def poly(row):return nmod_poly(row.tolist(),13)
D=poly(raw[0])+nmod_poly([0,1],13)**449
assert poly(raw[8])*poly(raw[9])%D==1
def at(t,arr):
 # Pair storage for F_13[u], u^2=2, consistent with qr81_project.matrix.
 x,y=t if isinstance(t,tuple) else (t,0)
 p=np.zeros(len(arr),np.int32);q=p.copy()
 for col in arr.T[::-1]:
  p,q=(x*p+2*y*q+col)%13,(x*q+y*p)%13
 return p+1j*q if isinstance(t,tuple) else p
def row46(t):
 raw46=np.frombuffer((here/'qr35.bin').read_bytes(),np.uint8).reshape((-1,6))
 tmp=ev(raw46[raw46[:,0]==0],47,1,t)[:,0,:]
 _,times_a,_,ids,*_=compress(t)
 slots=np.array([ids.index((int(w),j))for j,w in enumerate(wt)])
 v=np.zeros((1,len(ids)),tmp.dtype)
 for degree in range(46,-1,-1):
  v=times_a(v)
  for j,w in enumerate(wt):
   if w+degree<=46:v[0,slots[j]]+=tmp[46-w-degree,j]
  v=mod(v)
 return v
def deflate(t,augment=False):
 # Use direct evaluation away from D. The first column is a polynomial
 # also at the roots of D, where interpolation or exact division is required.
 e=at(t,raw)
 x,y=t if isinstance(t,tuple)else(t,0)
 r,s=1,0
 for _ in range(449):r,s=(r*x+2*s*y)%13,(r*y+s*x)%13
 r=(r+int(e[0].real))%13;s=(s+int(e[0].imag))%13
 if not r and not s:raise ValueError('D=0: use the polynomial first column, not this pointwise quotient.')
 u=pow((r*r-2*s*s)%13,-1,13)
 inv=complex(r*u%13,-s*u%13) if isinstance(t,tuple)else r*u%13
 phi=e[10:].reshape((-1,1))
 assert phi[0,0]==1 and phi[100,0]==0
 W=matrix(t)
 col=mod(mm(W,phi))
 W[:,:1]=mod(mm(col,np.array([[inv]])))
 if augment:
  V=row46(t)
  U=mod(mm(V,phi))
  D0=complex(r,s) if isinstance(t,tuple)else r
  tail=mod(mm(np.array([[D0]]),V[:,1:]))
  W=np.vstack((W,np.hstack((U,tail))))
 return W
if __name__=='__main__':
 assert [x for x in range(13)if not D(x)]==[4,7]
 for t in (4,7):
  e=at(t,raw)
  assert int(mod(mm(row46(t),e[10:].reshape((-1,1))))[0,0])==int(e[8])!=0
 assert fullrank(deflate(1,True)[:-1])==1539
 print('Deflated matrix at t=1: full rank. Verified the packed unit and its inverse.')

