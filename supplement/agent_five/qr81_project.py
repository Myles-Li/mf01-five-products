"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
# Matrices are specified by base coefficients and a fixed word list.
# Complex arrays are only pair storage for F13[u]/(u^2-2); never use complex division.
import os,struct,math,subprocess
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from flint import nmod_mat
fn=here/'qr81_matrix.bin'
def read():
 with fn.open('rb')as f:
  wt=np.frombuffer(f.read(81),np.uint8).astype(np.int32)
  rt=np.frombuffer(f.read(41),np.uint8).astype(np.int32)
  ds=[np.frombuffer(f.read(struct.unpack('<i',f.read(4))[0]),np.uint8).reshape((-1,6))for i in range(3)]
  assert not f.read(1)
 return wt,rt,ds
wt,rt,ds=read()
rw0=np.concatenate([rt+i for i in (0,3,5,6,8,8,10)])
def mod(T):
 if np.iscomplexobj(T):
  return (T.real%13)+1j*(T.imag%13)
 return T%13
def mm(A,B):
 # For two extension elements x+uy,v+uw, add 3*y*w to the real component
 # of their ordinary complex product, so that u^2=2 instead of -1.
 V=A@B
 if np.iscomplexobj(A) and np.iscomplexobj(B):
  V.real+=3*(A.imag.copy()@B.imag.copy())
 return V
def ev(v,N,n,t):
 i,j,z,a,b,x=v.T
 z=z.astype(np.int32)
 ext=isinstance(t,tuple)
 out=np.zeros((N,n,81),np.complex64 if ext else np.float32)
 tr,ti=t if ext else (t,0)
 pr,pi=1,0
 for k in range(N//2+1):
  ii=(z+2*k<N)&(b>=k)
  cf=np.array([math.comb(y,k)%13 for y in range(32)],np.int32)
  val=cf[b[ii]]*x[ii]
  np.add.at(out,(z[ii]+2*k,i[ii],j[ii]),val*(complex(pr,pi) if ext else pr))
  pr,pi=(pr*tr+2*pi*ti)%13,(pr*ti+pi*tr)%13
 return mod(out)
def prod(X,Y):
 return np.array([mod(sum(mm(X[i],Y[k-i])for i in range(k+1))) for k in range(min(len(X),len(Y)))])
def stack(N,t):
 C,M,R=[ev(v,N,n,t)for v,n in zip(ds,[81,81,41])]
 parts=[R,prod(R,C),prod(R,M)]
 parts.extend([prod(x,q)for x in parts[1:]for q in [C,M]])
 return np.concatenate(parts,axis=1),rw0
def fnmod(T):
 if np.iscomplexobj(T):
  assert not T.imag.any()
  T=T.real
 assert np.all(T==T.astype(np.uint8))
 return nmod_mat(T.shape[0],T.shape[1],T.astype(np.int32).ravel().tolist(),13)
def nmat(a):
 return np.array(a.entries(),np.uint8).reshape((a.nrows(),a.ncols())).astype(np.float32)
def indep(A):
 B,r=fnmod(A.T).rref()
 return (nmat(B)[:r]!=0).argmax(axis=1)
pick=[208,260,266]
def leading(A,rw):
 # Truncate at z^15; this function also accepts pure int64 input from the independent reader.
 order=np.argsort(rw,kind='stable')
 ri=order[indep(A[0,order])]
 ci=indep(A[0,ri].T)
 f=np.delete(np.arange(81),ci)
 assert len(ri)==78 and list(f)==[73,75,77] and max(rw[ri])==40
 p=A[:,ri]
 inv=nmat(fnmod(p[0][:,ci]).inv()).astype(A.dtype)
 Y=[]
 for k in range(15):
  row=mod(A[k,pick][:,ci]-sum(mm(Y[i],p[k-i][:,ci])for i in range(k)))
  Y.append(mod(mm(row,inv)))
 for k in range(15):
  v=mod(A[k,pick]-sum(mm(Y[i],p[k-i])for i in range(k+1)))
  if k<14:assert not v.any()
  else:
   assert not v[:,ci].any()
   H=v[:,f]
   assert (H==[[10,6,9],[12,7,0],[8,11,8]]).all() and int(fnmod(H).det())!=0
 return ri,p,Y
def adjusted(A,rw):
 ri,p,Y=leading(A,rw)
 q=[]
 for k in range(14,55):
  v=A[k,pick]if k<len(A)else np.zeros((3,81),A.dtype)
  q.append(mod(v-sum(mm(Y[i],p[k-i])for i in range(15)if 0<=k-i<len(p))))
 pp=np.zeros((43,81,81),A.dtype)
 pp[:,:78]=p
 pp[:41,78:]=q
 dr=np.concatenate([rw[ri],[40,40,40]])
 assert np.all(dr[:-1]<=dr[1:]) and fnmod(pp[0]).rank()==81
 return pp,dr
def compress(t):
 A,rw=stack(43,t)
 P,r=adjusted(A,rw)
 piv=[]
 for i in range(81):
  v=P[0,i].real.copy()
  for j,u in piv:
   v=(v-v[j]*u)%13
  j=np.where(v)[0][0]
  piv.append((j,(v*pow(int(v[j]),-1,13))%13))
 piv=np.array([j for j,u in piv])
 dc=r[np.argsort(piv)]
 assert np.all(dc>wt)
 A=np.concatenate([A,ev(ds[0],43,81,t),ev(ds[1],43,81,t)],axis=1)
 rw=np.concatenate([rw,wt+3,wt+5])
 Q=len(A[0])
 raw=np.zeros((43,Q+81,81),A.dtype)
 for j,n in enumerate(rw):raw[:n+1,j]=A[n::-1,j]
 for i in range(81):raw[dc[i],Q+i,i]=1
 for n in range(42,min(r)-1,-1):
  q=int(np.sum(r<=n))
  y=raw[n][:,piv[:q]]
  z=mod(mm(y,nmat(fnmod(P[0,:q][:,piv[:q]]).inv())))
  row=mm(z,P[:n+1,:q].transpose(1,0,2).reshape(q,-1)).reshape(Q+81,n+1,81).transpose(1,0,2)
  raw[n::-1]=mod(raw[n::-1]-row)
  assert not raw[n][:,piv[:q]].any()
 ids=[(k,j)for j in range(81)for k in range(wt[j],dc[j])]
 assert len(ids)==1539
 low=[i for i,(k,j)in enumerate(ids)if k<dc[j]-1]
 high=[i for i,(k,j)in enumerate(ids)if k==dc[j]-1]
 mat=np.vstack([raw[k,:,j] for k,j in ids]).T.copy()
 B=mat[Q:].copy()
 V=mat[:Q].copy()
 def mul_a(X):
  y=mm(X[:,high],B)
  y[:,np.array(low)+1]+=X[:,low]
  return mod(y)
 return V[:-162],mul_a,rw[:-162],ids,V[-162:-81],V[-81:],dc


def operators(t):
 V,mul,rw,ids,C0,M0,dc=compress(t)
 n=len(ids)
 loc=np.cumsum(np.concatenate([[0],dc-wt]))[:-1]
 def make(B):
  cm=np.zeros((n,n),B.dtype)
  cm[loc]=B
  for j in range(1,max(dc-wt)):
   ix=loc[j<dc-wt]+j
   cm[ix]=mul(cm[ix-1])
  return cm
 C=make(C0);M=make(M0)
 return V,mul,rw,ids,C,M

def choices():
 out=[]
 for line in (here/'qr81_choice.txt').read_text(encoding='ascii').splitlines():
  w,i,s=line.split();i=int(i);w=int(w);s="" if s=="-"else s
  assert w==int(rw0[i])+sum({'a':1,'c':3,'m':5}[q]for q in s)
  out.append((w,i,s))
 assert len(out)==1539 and len(set(out))==1539
 return out

def bounds(sel,ids):
 # The three adjusted rows lose 14 in a-degree, but may retain 7 extra
 # powers of t. Account for this every time a reduction can use these rows.
 base=(sum(w for w,i,s in sel)-sum(k for k,_ in ids))//2
 excess=[int(w-min(39,rw0[i])) for w,i,s in sel]
 assert base==18859 and max(excess)==18 and sum(excess)==17209
 assert max(w//2+7*e for (w,i,s),e in zip(sel,excess))==153
 assert base+7*sum(excess)==139322
 # Count *unreduced* rows with effective weight at most 54. A word of
 # C,M uses weight 3,5 respectively, with arbitrary extra a-powers.
 count=[]
 for n in range(55):
  count.append(n+1+(count[n-3]if n>=3 else 0)+(count[n-5]if n>=5 else 0))
 assert 3*count[14]==288 and sum(count[54-int(n)]for n in rt)==29837
 assert sum(55-w for w in wt)==3136 and base+7*288==20875

def matrix(t):
 """Evaluate the selected 1539-row polynomial matrix at an integer or pair (x,y) meaning x+y*u, u^2=2."""
 V,mul,rw,ids,C,M=operators(t)
 sel=choices()
 n=len(ids)
 out=np.zeros((n,n),V.dtype)
 loc={(i,s):k for k,(_,i,s) in enumerate(sel)}
 for k,(_,i,s)in enumerate(sel):
  if not s:out[k]=V[i]
  else:assert (i,s[:-1])in loc
 for h in range(1,1+max(len(s) for _,_,s in sel)):
  for ch in 'acm':
   ix=[k for k,(_,i,s)in enumerate(sel)if len(s)==h and s[-1]==ch]
   for z in range(0,len(ix),64):
    kk=ix[z:z+64]
    jj=[loc[sel[k][1],sel[k][2][:-1]] for k in kk]
    out[kk]=mul(out[jj]) if ch=='a' else mod(mm(out[jj],C if ch=='c' else M))
 assert max(k for k,_,_ in sel)==54
 bounds(sel,ids)
 return out

def fullrank(T):
 # Avoid conversion via millions of boxed integers.
 n=len(T)
 mat=nmod_mat(n,n,13)
 for i,row in enumerate(T):
  assert np.all(row==row.astype(np.uint8))
  for j,x in enumerate(row.astype(np.uint8).tolist()):
   if x:mat[i,j]=x
 return mat.rank()
def independent():
 # Cross-check all leading coefficients with a separate integer convolution.
 # For t=1 also use univariate row reduction on the full 287 input rows in a.
 name=here/'qr81_check.bin'
 assert not name.exists()
 try:
  for t in range(8):
   stop=43 if t==1 else 15
   cmd=[str(here/'qr81_row.exe'),str(fn),str(name),str(t),str(stop)]
   data=subprocess.check_output(cmd,text=True,timeout=15)
   with name.open('rb')as f:
    assert f.read(81)==wt.astype(np.uint8).tobytes()
    assert f.read(287)==rw0.astype(np.uint8).tobytes()
    A=np.frombuffer(f.read(),np.uint8).reshape((stop,287,81))
   leading(A[:15].astype(np.int64),rw0)
   if stop==43:
    assert (A==stack(43,t)[0]).all()
    assert 'residual 0 ' in data
    print(data.strip())
    rev=subprocess.check_output(cmd+['reverse'],text=True,timeout=15)
    assert 'residual 0 'in rev
    print(rev.strip())
  print('Verified order 14 and fixed invertible block by interpolation at 8 points.')
 finally:
  name.unlink(missing_ok=True)

if __name__=='__main__':
 if '--cross' in sys.argv:
  independent()
 else:
  for t in range(8):leading(*stack(15,t))
  from hashlib import sha256
  W=matrix(1)
  assert fullrank(W)==1539
  print('Leading block and selected 1539-row matrix verified at t=1.')
  print('sha256',sha256(W.astype(np.uint8).tobytes()).hexdigest())

