"""Independent projected audit of the matrix inputs. This is a randomized
cross-check, not part of the deterministic proof. Read AUDIT_PRESENT.md.
Usage: python -B audit_projection.py 180 [--fresh] [--level 25] [--save]"""
from audit_layout import Audit,here,source,W,wt,times,os,np
import argparse,time,math
from flint import nmod_mat,ctx
ctx.threads=1
N=48
# Let S^48=2. Then ord(S)=576 and [F13(S):F13]=48.
assert next(i for i in range(1,13) if pow(2,i,13)==1)==12
assert [i for i in range(1,577) if 576%i==0 and i//math.gcd(i,48)==12]==[576]
assert next(i for i in range(1,49) if pow(13,i,576)==1)==48
def make_challenge(k,n,fresh,save):
    path=here/f'challenge_{k}.bin'
    if fresh or save:
        data=bytearray()
        while len(data)<n*N:
            # 247=19*13. Discarding the rest makes each residue equiprobable.
            data.extend(b%13 for b in os.urandom(n*N) if b<247)
        data=bytes(data[:n*N])
        if save:
            with path.open('xb') as f:f.write(data)
    else:data=path.read_bytes()
    phi=np.frombuffer(data,dtype=np.uint8).reshape(n,N)
    assert phi.max()<13
    return phi.astype(np.float64)
def monomials(i,total):
    # Iteration order of multipliers h,d. No C++ bit packing.
    for h in range(total//5+1):
        for d in range((total-5*h)//4+1):
            yield (i,total-4*d-5*h,d,h)
def code(m):
    i,z,d,h=m
    return ((i*52+z)*13+d)*11+h
def solve_projection(a,phi,level):
    equations=[]
    for w,terms in source(a.path/'relative.txt'):
        high=[];low=[]
        for (m,k),v in terms.items():
            (high if wt(m)==w else low).append((code(m),k,v))
        assert len(low)<50000 and all(k==0 for _,k,_ in high)
        def arr(x):
            return tuple(np.asarray(row,dtype=np.int32) for row in np.array(x,dtype=np.int32).reshape(-1,3).T)
        equations.append((w,arr(high),arr(low)))
    equations.sort(key=lambda row:row[0])
    mons=[[m for i in range(9) for m in monomials(i,w-W[i])] for w in range(level+1)]
    order={m:j for j,m in enumerate(m for block in mons for m in block)}
    lut=np.full(9*52*13*11,-1,dtype=np.int32)
    # Every legal monomial has exponents <= (51,12,10). All such keys are distinct.
    idx=np.array([code(m) for m in order],dtype=np.int32)
    assert len(set(idx))==len(order)
    X=np.zeros((len(order),N+22),dtype=np.int32)
    shift=np.lib.stride_tricks.sliding_window_view(X,N,axis=1)
    local=np.full_like(lut,-1)
    raw=[];nsource=nterms=nempty=0
    for w,items in enumerate(mons):
        ids=np.array([order[m] for m in items])
        keys=idx[ids]
        local[keys]=range(len(keys))
        assign=[j for j,m in enumerate(items) if m in a.pos]
        unknown=[j for j,m in enumerate(items) if m not in a.pos]
        vals=np.zeros((len(items),N),dtype=np.int32)
        vals[assign]=phi[[a.pos[items[j]] for j in assign]]
        sources=[(code(mult),high,low) for r,high,low in equations for mult in monomials(0,w-r)]
        nsource+=len(sources)
        if sources:
            A=np.zeros((len(sources),len(items)),dtype=np.int32)
            L=np.zeros((len(sources),N),dtype=np.int32)
            for j,(inc,(hi,_,c),(lo,k,v)) in enumerate(sources):
                sel=local[hi+inc]
                assert np.all(sel>=0)
                A[j,sel]=c
                prev=lut[lo+inc]
                assert np.all(prev>=0)
                nterms+=len(prev)
                # k<=21. Multiplication by S^k wraps k entries with factor 2.
                L[j]=np.einsum('i,ij->j',v,shift[prev,22-k])
            L%=13
            # Obtain lexicographically earliest independent original rows by FLINT
            # on the transpose. Solve their full square system at once.
            R,r=nmod_mat(A.T.tolist(),13).rref()
            assert r==len(unknown)>0
            choose=np.fromiter((next(j for j in range(R.ncols()) if R[i,j]) for i in range(r)),dtype=np.int32)
            assert len(set(choose))==r
            Y=-(L[choose]+A[np.ix_(choose,assign)]@vals[assign])%13
            mat=nmod_mat(A[np.ix_(choose,unknown)].tolist(),13)
            sol=mat.solve(nmod_mat(Y.tolist(),13))
            vals[unknown]=np.asarray(sol.tolist(),dtype=np.int32)
            check=(L+A@vals)%13
            assert not np.any(check[choose])
            if w>=45:
                for row in check:
                    if np.any(row):raw.append((w,row.copy()))
                nempty+=len(check)-r-int(np.count_nonzero(check.any(axis=1)))
        else:assert not unknown
        local[keys]=-1
        X[ids,:22]=2*vals[:,-22:]
        X[ids,22:]=vals
        lut[keys]=ids
    print('levels 0..',level,'monomials',len(order),'sources',nsource,'lower terms',nterms,
          'raw',len(raw),'zero projected dependencies >=45',nempty,flush=True)
    return order,X[:,22:].copy(),raw

class Project:
    def __init__(self,a):
        self.a=a
        k=np.arange(38)[:,None]
        s=np.arange(N)[None,:]
        self.index=((s-k)%N)[:,None,:]
        self.wrap=(1+(s<k))[:,None,:]
        self.buf=np.zeros((38,len(a.basis)),dtype=np.float64)
    def dot(self,w,v,phi):
        if isinstance(v,int):return phi[v]
        # Row times a matrix of independent linear forms, batched by q power.
        # Dot products use only integers <=2373*144 before wrap and summation.
        count=w//2+1
        num=self.a.dim[w]
        x=np.frombuffer(v,dtype=np.uint8)
        A=self.buf[:count,:num]
        A.fill(0)
        cursor=0
        for j,(n,length) in enumerate(self.a.blocks[w]):
            A[j,:n]=x[cursor:cursor+n]
            cursor+=length
        assert cursor==len(x)
        z=(A@phi[:num]).reshape(count,-1,N)
        r=np.take_along_axis(z,self.index[:count],axis=2)
        return ((r*self.wrap[:count]).sum(axis=0)%13).reshape(-1)
def audit_relations(a,phi,level,P):
    order,X,raw=solve_projection(a,phi,level)
    ops=[[],[],[]]
    raw_index=0
    for j,w,v in a.relations():
        if j<0:
            if w<=level:
                rw,target=raw[raw_index]
                assert rw==w and np.array_equal(target,P.dot(w,v,phi)),('raw',raw_index,w)
                raw_index+=1
        else:
            m=times(a.basis[len(ops[j])],j)
            if w<=level:
                assert np.array_equal(X[order[m]],P.dot(w,v,phi)),('op',j,w,m)
            ops[j].append((w,v) if j<2 else None)
    assert len(raw)==raw_index
    print('projected operators',*[a.dim[level-j] for j in (1,4,5)],'match',flush=True)
    return ops,raw
def operator_dual(a,phi,P,ops):
    # D^j phi is the form evaluating each formal multiplication by d^j.
    # For high z, m=d^j m0 with wt(m0)<top. Evaluate z*m0 with D^j phi.
    def step_d(prev,j):
        new=np.zeros_like(prev)
        for i,m in enumerate(a.basis[:a.dim[75-4*j]]):
            if i<len(ops[1]):
                w,v=ops[1][i]
                new[i]=P.dot(w,v,prev)
            else:new[i]=prev[a.pos[times(m,1)]]
        return new
    pending={}
    for i,m in enumerate(a.basis[:a.dim[74]]):
        j=max(0,(wt(m)-a.top)//4+1)
        u=a.pos[times(m,1,-j)]
        assert u<len(ops[0])
        w,v=ops[0][u]
        assert w+4*j==wt(m)+1
        pending.setdefault(j,[]).append((i,w,v))
    Z=np.zeros_like(phi)
    orig=phi
    for power in range(max(pending)+1):
        for i,w,v in pending.get(power,()):Z[i]=P.dot(w,v,phi)
        if power<max(pending):
            phi=step_d(phi,power+1)
            if not power:D=phi
    print('z,d dual operators through weight 75, z-splits',a.nhigh,'max d exponent',max(pending),flush=True)
    return np.hstack((orig,Z,D))
def main(a,fresh,level,save):
    t=time.perf_counter()
    phi=make_challenge(a.case,len(a.basis),fresh,save)
    if level is None:level=a.top
    assert 6<=level<=a.top
    P=Project(a)
    ops,raw=audit_relations(a,phi,level,P)
    print('low agreement in',round(time.perf_counter()-t,3),'s',flush=True)
    if level<a.top:return
    forms=operator_dual(a,phi,P,ops)
    mat=[]
    for w,j,i,v in a.poly([w for w,r in raw]):
        trial=P.dot(w,v,forms).reshape(3,N)
        ref=raw[i][1] if j<0 else mat[i][j+1]
        assert np.array_equal(trial[0],ref),('poly row',len(mat),'parent',j,i)
        mat.append(trial)
    print(a.case,'projected agreement on all',len(mat),'matrix rows in',round(time.perf_counter()-t,3),'s',flush=True)
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('case',type=int)
    cli.add_argument('--fresh',action='store_true')
    cli.add_argument('--save',action='store_true')
    cli.add_argument('--level',type=int)
    args=cli.parse_args()
    main(Audit(args.case),args.fresh,args.level,args.save)
    if os.name=='nt':
        import ctypes as c
        class Mem(c.Structure):
            _fields_=[('size',c.c_uint32),('faults',c.c_uint32),('peak',c.c_size_t),('rest',c.c_size_t*7)]
        info=Mem()
        info.size=c.sizeof(info)
        assert c.windll.psapi.GetProcessMemoryInfo(c.c_void_p(-1),c.byref(info),info.size)
        print('peak MiB',round(info.peak/(1<<20),2))
