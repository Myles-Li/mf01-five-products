"""Alternative exact check with FLINT reduced row echelon forms, over F_13.
The computation keeps the previous homogeneous quotient instead of its pivots.
"""
from base170 import rows, prepare, check, nmod_mat

def rank_profile(wc,gen):
 parts=[]
 prev=0
 dims=[]
 ids={}
 for n in range(46):
  count=0
  for j,w in enumerate(wc):
   for k in range((n-w)//3+1):
    key=(n-w-3*k,k,j)
    assert key not in ids
    ids[key]=(n,count)
    count+=1
  lines=[(n-r-3*k,k,row)for r,row in gen for k in range((n-r)//3+1)]
  L=len(lines)
  blocks=[nmod_mat(L,A.nrows(),13) for A in parts]+[nmod_mat(L,count,13)]
  for i,(u,v,row)in enumerate(lines):
   for x,y,j,t in row:
    h,k=ids[u+x,v+y,j]
    blocks[h][i,k]=t
  old=nmod_mat(L,prev,13)
  for A,B in zip(blocks,parts):
   assert A.ncols()==B.nrows() and B.ncols()==prev
   old+=A*B
  C=nmod_mat(L,count+prev,13)
  for i in range(L):
   for j in range(count):C[i,j]=blocks[-1][i,j]
   for j in range(prev):C[i,count+j]=old[i,j]
  rr,rank=C.rref()
  heads={}
  for i in range(rank):
   j=next(j for j in range(count+prev)if rr[i,j])
   assert rr[i,j]==1 and j not in heads
   heads[j]=i
  keep=[j for j in range(count+prev)if j not in heads]
  dim=len(keep)
  assert dim==count+prev-rank
  def mat(lo,size):
   out=nmod_mat(size,dim,13)
   for i in range(lo,lo+size):
    if i in heads:
     for j,k in enumerate(keep):out[i-lo,j]=-rr[heads[i],k]
    else:out[i-lo,keep.index(i)]=1
   return out
  older=mat(count,prev)
  parts=[B*older for B in parts]+[mat(0,count)]
  prev=dim
  dims.append(dim)
 return dims

if __name__=='__main__':
 check(rank_profile(*prepare(rows())))

