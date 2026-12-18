"""Portable verification for all three prime-field projections.
Input: files in cert_hankel27. Requires numpy, no python-flint, no C++.
"""
from verify_ordinary27_hankel import *
from itertools import permutations
def operators(k):
 a,b,keys,raw,off,_=load(k)
 assert a.shape==(7269,5) and b.shape==(7266,5)
 radix=a.max(0).astype(np.int64)+b.max(0)+1
 assert (keys<radix).all()
 pitch=np.cumprod(np.r_[1,radix[::-1][:-1]])[::-1]
 i,j,key=a@pitch,b@pitch,keys@pitch
 assert len(set(key))==len(key)
 d=np.diff(off)
 coeff=np.zeros((len(d),max(d)),np.int32)
 coeff[np.repeat(np.arange(len(d)),d),np.arange(len(raw))-np.repeat(off[:-1],d)]=raw
 w=a@W;v=b@W
 def check(q,X,Y):
  # All entries in 0..12. Ordinary integer multiplication has no overflow.
  powers=np.array([pow(q,r,13)for r in range(coeff.shape[1])],np.int32)
  table=np.full(int(radix.prod()),255,np.uint8)
  table[key]=coeff@powers%13
  assert X.shape==(7266,Y.shape[1]) and X.dtype==np.uint8 and X.max()<13
  X=X.astype(np.int32)
  for l in range(0,len(i),240):
   s=slice(l,l+240)
   c=table[i[s,None]+j[None,:]]
   c[w[s,None]+v[None,:]<51]=0
   assert c.max()<13
   assert not ((c.astype(np.int32)@X-Y[s])%13).any(),(k,q,l)
 return check

def local(k,q):
 # Return the necessary relations and possible ratios for points, not jets.
 if (k,q)==(1,1):
  R=np.array([[1,8,4,11,4,10,12]],np.int32)
  V=R[0]
 elif (k,q) in [(2,8),(2,11)]:
  R=np.array([[1,0,12,6,4,7,10],[0,1,11,1,7,6,8]] if q==8 else
             [[1,0,4,6,2,10,9],[0,1,3,10,3,7,9]],np.int32)
  # Z^2=alpha+beta Z is a perfect square relation over ANY extension.
  r=int(7*R[1,6]%13)
  assert (r*r+R[0,6])%13==0 and (2*r-R[1,6])%13==0
  V=(R[0]+r*R[1])%13
 else:return np.eye(7,1,dtype=np.int32),None
 n=len(R)
 assert np.array_equal(R[:,:n],np.eye(n,dtype=np.int32))
 Y=np.eye(7,dtype=np.int32)[:,n:]
 Y[:n]=(-R[:,n:])%13
 assert not (R@Y%13).any()
 one,Z,A,C,E,G,S=map(int,V)
 assert one==1 and Z and S==Z*Z%13
 b=pow(Z,-1,13)
 return Y,tuple(x%13 for x in (A*b,b,C*b*b,2+q*b*b,E*b**3,G*b**3))

def mul(U,V,n):
 return [sum(U[j]*V[h-j]for j in range(max(0,h+1-len(V)),min(h+1,len(U))))%13 for h in range(n+1)]
def root(P,n):
 A=[1];assert P[0]==1
 for i in range(1,n+1):
  A.append((P[i]-sum(A[j]*A[i-j]for j in range(1,i)))*7%13)
 return A
def direct(k,pt):
 # Descending coefficient arrays. Build P from its original factored form.
 a,b,c,d,e,g=pt
 Q=[1,a,b,c,d,e]
 M=[1]
 for i in range(14+k):M=mul(M,[1,-1],i+1)
 P=mul(M,Q,32)
 P[6]=(P[6]+g)%13;P[19]=(P[19]-2*g)%13
 assert P[-1]==0 and (sum(P)+g)%13==0 and g*e
 S=root(P,16);B=root(S,8)
 G=[(x-y)%13 for x,y in zip(mul(S,S,32),P)]
 J=[(x-y)%13 for x,y in zip(mul(B,B,16),S)]
 assert not any(G[:20]+J[:10])
 L=[]
 for i in range(4):L.append((G[20+i]-sum(B[i-r]*L[r]for r in range(i)))%13)
 H=[(x-y)%13 for x,y in zip(G[20:],mul(B,L,12))]
 assert not any(H[:4]) and (2*L[1]-B[1]*L[0])%13==0 and (H[5]-B[1]*H[4])%13==0
 def proj(U):
  v=[(x-U[0]*y)%13 for x,y in zip(U,B)]
  assert not v[1]
  return [v[2],v[3],(v[5]-7*B[1]*v[4])%13]
 j,t,r=map(proj,(J[8:],H[4:],mul(L,L,8)))
 det=sum((-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:])*j[p[0]]*t[p[1]]*r[p[2]] for p in permutations(range(3)))%13
 return sum(Q)%13,det,(-16*det)%13

def verify_all(k):
 check_inputs([k])
 check=operators(k)
 points=[]
 with np.load(bundle/f"rhs{k}.npz",allow_pickle=False)as data:
  assert sorted(data.files)==sorted(["V"]+[f"x{q}" for q in range(13)])
  V=data["V"]
  assert V.dtype==np.uint8 and V.shape==(7269,7,15) and V.max()<13
  w=load(k)[0]@W
  deg=w[:,None]+np.array([52,54,54,56,58,58,56])[None,:]-72
  assert not V[deg[:,:,None]<4*np.arange(15)[None,None,:]].any()
  for q in range(13):
   Y,pt=local(k,q)
   if pt is not None:
    Q1,d,e=direct(k,pt)
    print("k,q,point,Q(1),det,scaled det",k,q,pt,Q1,d,e,flush=True)
    assert not Q1 or d
    points.append(pt)
   powers=np.array([pow(q,i,13)for i in range(15)],np.int32)
   X=data[f"x{q}"]
   assert X.shape==(7266,Y.shape[1]) and X.dtype==np.uint8 and X.max()<13
   check(q,X,((V@powers)@Y)%13)
 assert len(points)==[1,2,0][k-1]
 print("case",k,"13 identities verified",flush=True)
if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or (1,2,3)):verify_all(k)
