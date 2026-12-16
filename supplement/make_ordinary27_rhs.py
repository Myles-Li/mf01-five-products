"""Generate small solutions of C(1,q) X = V Y. See ORDINARY27_RHS.md."""
from ordinary27_rhs import *
def choose(k,q):
 # The rows are coefficients of 1,Z,A,C,E,G,Z^2 respectively.
 r={(1,1):[[1,8,4,11,4,10,12]],
    (2,8):[[1,0,12,6,4,7,10],[0,1,11,1,7,6,8]],
    (2,11):[[1,0,4,6,2,10,9],[0,1,3,10,3,7,9]]}.get((k,q),[])
 if not r:return np.eye(7,dtype=np.int64)[:,:1]
 m=len(r)
 Y=np.eye(7,dtype=np.int64)[:,m:]
 Y[:m]=(-np.array(r,dtype=np.int64)[:,m:])%13
 return Y
def pack(k,build):
 terms=shifts()
 # Share the same table generation as the prototype. In the certificate
 # only seven right hand sides are used, of weights 52 to 58.
 assert np.array_equal(exps(terms)[56:63],exps(terms)[:7]+[14,0,0,0,0])
 ptr,coeff=setup(k,terms,build)
 V=coeff[ptr[:,56:63]].astype(np.uint8)
 assert not V[:,:,15:].any()
 return V[:,:,:15].copy()
def solve(k,q,V,exe="tmp/ordinary27_hankel.exe"):
 b=base(k)
 pows=np.array([pow(q,i,13)for i in range(V.shape[2])])
 Y=choose(k,q)
 A=((V@pows)@Y%13).astype(np.uint8)
 path=b+f".solve_{q}"
 with open(path,"wb")as f:
  np.array([A.shape[1]],dtype="<i4").tofile(f)
  A.tofile(f)
 out=subprocess.check_output([exe,b,"1",str(q),path+".piv",path],text=True)
 rank=int(out.split()[5])
 assert rank==sizes[k-1]-drops[k-1][q]
 res=np.fromfile(path+".red",np.uint8).reshape(7269-rank,A.shape[1])
 assert not res.any(),(k,q,basis(res)[:4])
 X=np.fromfile(path+".red.sol",np.uint8).reshape(7266,A.shape[1])
 print(k,q,rank,'solved',X.shape,flush=True)
 return X
def evidence(k,exe="tmp/ordinary27_hankel.exe",build=True):
 V=pack(k,build)
 outputs={"V":V}
 for q in range(13):outputs[f"x{q}"]=solve(k,q,V,exe)
 return outputs
def name_rhs(k):return bundle/f"rhs{k}.npz"
def write(k,exe="tmp/ordinary27_hankel.exe",build=True):
 data=evidence(k,exe,build)
 if name_rhs(k).exists():
  with np.load(name_rhs(k),allow_pickle=False) as v:
   assert all(np.array_equal(x,v[key]) for key,x in data.items())
 else:np.savez_compressed(name_rhs(k),**data)
if __name__=='__main__':
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or (1,2,3)):
  subprocess.run(["tmp/ordinary27_dual.exe",base(k),"-142"],check=True)
  write(k)

