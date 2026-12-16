"""Exact local q-saturation using V recovered from a certified rwatch run."""
from localmod import *
from struct import unpack
def loadres(path):
 with open(path,'rb')as f:
  tag,n,N,L,r=unpack('<5i',f.read(20));assert tag==0x806992 and 0<L<=512
  m=P(list(f.read(L))+[1],13)
  k=[];cut=[]
  for _ in range(7):
   d,=unpack('<i',f.read(4));assert 1<=d<=r+1
   a=P(list(f.read(d)),13);assert int(a[0])==1
   k.append(a);cut.append(d-1)
  blob=f.read();span=((n+3)//4)*4*7
  assert len(blob)==span*(L+r)and max(blob)<13
 return n,N,L,r,m,k,blob,span,cut
def trows(F):
 T=[[zero]*7 for _ in range(7)]
 T[0][0]=F[0]
 for i in range(1,7):T[i][i]=F[i+1];T[i][0]=-F[i+7]
 return T
def row_residues(initial,final,data,mod):
 n,N,L,r,m,k,blob,span,cut=data
 assert not m%mod
 T=trows(final)
 V=[]
 for i,z in enumerate(k):
  scalar=(one/int(z.leading_coefficient())) if i==0 else one
  if i==0:assert final[0]==initial[0]*z*scalar
  else:assert all(final[j]==initial[j]*z for j in (i+1,i+7))
  # z(s) V_[0,N](s) plus z(s) times the terms above N, truncated at N+cut[i].
  # Even if high coefficients of z vanish this only changes the tentative
  # cutoff. Recover the actual tail budget from the recorded row length.
  row=[]
  coeffs=[(pow(s,N+j,mod)*(z.truncate(cut[i]-j+1)))%mod for j in range(1,cut[i]+1)]
  for j in range(n):
   pos=(j//4*7+i)*4+j%4
   v=P(list(blob[pos:pos+span*L:span]),13)
   v=z*v
   for u,c in enumerate(coeffs):
    if blob[pos+span*(L+u)]:v+=c*blob[pos+span*(L+u)]
   row.append((v*scalar)%mod)
  V.append([x%mod for x in T[i]]+row)
 return V
def eliminate(A,q,m,columns):
 # Multipliers are polynomial lifts from the residue field.
 first=0;used=[]
 for j in columns:
  i=next((i for i in range(first,len(A))if A[i][j]%q),None)
  if i is None:continue
  used.append(j)
  A[first],A[i]=A[i],A[first]
  g,w,_=A[first][j].xgcd(q);assert g==one
  A[first]=[(v*w)%m for v in A[first]]
  for k in range(len(A)):
   if k==first:continue
   a=A[k][j]%q
   if a:A[k]=[(u-a*v)%m for u,v in zip(A[k],A[first])]
  first+=1
  if first==len(A):break
 return used
def saturate(A,q,E):
 m=q**E
 assert len(A)==7 and len(A[0])>=7
 for step in range(E):
  piv=eliminate(A,q,m,range(len(A[0])))
  print('local layer',step,'rank',len(piv),'pivots',piv,flush=True)
  if len(piv)==7:break
  assert step+1<E
  m=m//q
  for i,raw in enumerate(A):
   if i>=len(piv):
    assert all(not a%q for a in raw)
    A[i]=[a//q for a in raw]
   else:A[i]=[a%m for a in raw]
 T=[[t%q for t in row[:7]]for row in A]
 pivot=eliminate(T,q,q,range(1,7))
 if any(row[0]and not any(row[1:])for row in T):return None
 free=[i for i in range(1,7)if i not in pivot]
 out=[[zero]*(len(free)+1)for _ in range(6)]
 for i,j in enumerate(pivot):out[j-1]=[-T[i][k]for k in [0]+free]
 for i,j in enumerate(free):out[j-1][1+i]=one
 return out
def branches(initial,final,path):
 data=loadres(path)
 m=exceptional(final)
 for q,_ in m.factor()[1]:
  p=depth(final,q)
  print('factor',q,'depth',p,flush=True)
  if any(not h%q and c%q for h,c in zip(final[2:8],final[8:])):
   yield q,None;continue
  if data[4]%(q**p):
   print("not enough retained precision");yield q,[];continue
  a=row_residues(initial,final,data,q**p)
  yield q,saturate(a,q,p)
if __name__=='__main__':
 for q,A in branches(read(sys.argv[1]),read(sys.argv[2]),sys.argv[3]):print('branch',q,'affine',A,flush=True)

