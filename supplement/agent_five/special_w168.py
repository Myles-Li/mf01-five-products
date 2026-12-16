"""Fixed-b F13 test. Only scalar and eleven-column relations from wfront168.
All matrices act on the left of a column of generator values."""
from wfront168 import setup,dump,HERE,nmod_mat,Path,subprocess,sys,tempfile

def inspect(k,name,S):
    n=S[0].nrows()
    I=S[0]**0;O=0*I
    c,d,f,h,v,u=S
    def conv(Q,T,i):
        return sum((Q[j]*T[i-j]for j in range(max(0,i-len(T)+1),min(len(Q),i+1))),O)
    H=[I,I,k*I,c,d,f,h]
    W=[conv(H,H,i)for i in range(7)]+[v]
    P=W+[O]*5+[-u*x for x in W]+[O]*12
    H=[I]
    for j in range(1,17):H.append(7*(P[j]-conv(H,H,j)))
    G=[conv(H,H,i)-P[i]for i in range(33)]
    g=-G[19];ell=G[20]
    end=g**13-sum((x**13*u**(19-i)for i,x in enumerate(W)),O)
    def joined(L):
        return nmod_mat(sum((A.tolist()for A in L),[]),13)
    def rankrows(M):
        R,t=M.rref()
        return nmod_mat(R.tolist()[:t],13)if t else nmod_mat(0,n,13)
    basis=nmod_mat([M.tolist()[0]for M in [I]+S],13)
    print(name,"rank first seven",basis.rank())
    J=rankrows(joined([a*b-b*a for i,a in enumerate(S)for b in S[:i]]))
    rr=[J.nrows()]
    while 0<J.nrows()<n:
        K=rankrows(joined([J]+[J*x for x in S]))
        if K.nrows()==J.nrows():break
        J=K;rr.append(J.nrows())
    print("commutator rank closure",rr)
    if n-J.nrows()==1:
        A=nmod_mat(J.tolist()+[I.tolist()[0]],13)
        if A.rank()==n:
            V=A.inv()*nmod_mat([[0]]*(n-1)+[[1]],13)
            T=[int((a*V)[0,0])for a in S]
            assert all(x*V==r*V for r,x in zip(T,S))
            print("unique after closure",T,"g,l,end",[int((x*V)[0,0]) for x in [g,ell,end]])
        else:print("target forced zero")
    commute=all(a*b==b*a for a in S for b in S)
    print(name,"dimension",n,"commute",commute,"rank end",end.rank(),
          "rank g,v,l",g.rank(),v.rank(),ell.rank(),flush=True)
    if n==1:
        print("unique",[int(x[0,0])for x in S+[g,ell]],"residual",int(end[0,0]))
    if end.rank()==n or joined([J,end]).rank()==n:return True
    # At a genuine point g, ell, u, v do not vanish. The generator column
    # is in the image of this product, with nonzero scalar multiplier.
    M=(g*ell*u*v)**n
    print("ranks endpoint on open image",(end*M).rank(),M.rank())
    return (end*M).rank()==M.rank()
def check(k,D=105,first=85,nosec=False):
    inp,tests,names=setup(k,not nosec)
    targets=['pl','l2','lg','lv2','Ag','v2g2']
    chosen=[tests[names.index(s)]for s in targets]
    print('b',k,'D',D,'secant',not nosec,'targets',targets,flush=True)
    with tempfile.TemporaryDirectory(dir=HERE)as td:
        p=Path(td)
        dump(p/'in.dat',inp);dump(p/'test.dat',chosen)
        z=subprocess.run([HERE/'special_w168.exe',p/'in.dat',p/'test.dat',str(D),str(first),p/'out.dat'],
                         text=True,capture_output=True,
                         creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
        print(z.stdout,flush=True)
        z.check_returncode()
        done=False
        if '--save'in sys.argv:(HERE/f'special_w168_b{k}.dat').write_bytes((p/'out.dat').read_bytes())
        with (p/'out.dat').open()as f:
            for line in f:
                d,tag,n=map(int,line.split())
                label=targets[tag]
                if n==0:
                    print("target zero",label)
                    done=True;continue
                S=[nmod_mat([list(map(int,next(f).split()))for j in range(n)],13)for i in range(6)]
                done|=inspect(k,label,S)
        print("excluded",done)
        return done
if __name__=='__main__':
    assert check(int(sys.argv[1]),nosec='--nosec'in sys.argv)

