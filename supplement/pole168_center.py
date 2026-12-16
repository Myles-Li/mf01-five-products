from finite168_pivot import inputs,forms,nmod_mpoly_ctx
R=nmod_mpoly_ctx.get(tuple("hvcfegub"),13)
h,v,c,f,e,g,u,b=R.gens()
w=[1,1,1,2,3,1,3,2]
P=inputs(b,c,h**0*2,e,f,v,h,u);P[19]-=g
F,L,j,E,Q=forms(P)
def cut(p,k):
    return R.from_dict({m:x for m,x in p.to_dict().items()if sum(a*b for a,b in zip(m,w))<=k})


def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]])for i,x in enumerate(M[0]) if x),0*h)
def checkpoint(B):
    z=0*h
    ev=lambda p:p.compose(h,z,z,(11*h*h+2*h**6 if B else z),z,z,z,B*h*h)
    eq=list(F.values())
    assert all(not ev(p)for p in eq)
    keys='ceuf'
    J=[[ev(p.derivative(k))for k in keys]for p in eq]
    M=J[:4]
    d=det(M)
    assert int(d[(0,)*8])
    def sol(rhs):
        return [det([row[:i]+[val]+row[i+1:] for row,val in zip(M,rhs)])for i in range(4)]
    y='v' if B else 'g'
    I=keys+y
    rhs=[-ev(p.derivative(y))for p in eq]
    w=sol(rhs)+[d]
    assert all(sum(r*q for r,q in zip(row,w))==value*d for row,value in zip(J[:4],rhs[:4]))
    for row,t in zip(J[4:],rhs[4:]):
        assert not(sum(r*q for r,q in zip(row,w))-t*d)
    rhs2=[-sum(ev(p.derivative(i).derivative(k))*r*t for i,r in zip(I,w)for k,t in zip(I,w))for p in eq]
    w2=sol(rhs2)
    for row,t in zip(J[4:],rhs2[4:]):
        assert not(sum(r*q for r,q in zip(row,w2))-t*d)
    print('pivot',d)
    if B==10:
        for vec in (j,E,Q):
            p=vec[1]-2*h*vec[0]
            dx=sum(ev(p.derivative(k))*r for k,r in zip(I,w))
            d2x=sum(ev(p.derivative(i).derivative(k))*r*t for i,r in zip(I,w)for k,t in zip(I,w))*d+sum(ev(p.derivative(k))*r for k,r in zip(keys,w2))
            assert not dx and not d2x
            p=vec[0]
            assert not sum(ev(p.derivative(k))*r for k,r in zip(I,w))
    Fb=ev(F[18].derivative('b'))
    Ff=ev(F[18].derivative('f'))
    assert int(Ff[(0,)*8])
    for vec in (j,E,Q):
        p=vec[0]
        assert ev(p.derivative('b'))*Ff-ev(p.derivative('f'))*Fb==0
    assert all(not ev(vec[1]) for vec in (j,E,Q))
    assert [ev(vec[0])for vec in (j,E,Q)]==[0,0 if B else h**26,0]
    if B==0:
        for vec in (j,E,Q):
            assert not sum(ev(vec[0].derivative(k))*r for k,r in zip(I,w))
def initial():
    q={'c':0*h,'e':0*h,'f':0*h,'u':0*h}
    def repl(p,n=3):
        return cut(cut(p,n).compose(*(q.get(i,x)for i,x in zip('hvcfegub',R.gens()))),n)
    for _ in range(4):
        for i,k,s in [(19,'c',7),(18,'f',9),(9,'e',4),(17,'u',1)]:
            q[k]-=repl(F[i])/s
    assert all(not repl(F[i]) for i in (9,17,18,19))
    X=v*(b-10*h*h);Y=g*b
    assert repl(F[21])==10*X+11*Y+12*v**3+6*v*v*g+v*g*g+8*g**3
    assert repl(F[25])==3*X+Y+6*v**3+8*v*v*g+4*v*g*g+6*g**3
    assert [repl(vec[0],2)for vec in (j,E,Q)]==[6*v*v+g*g,10*v*v+8*v*g+6*g*g,6*v*v+4*v*g]
    assert [repl(vec[1],2)for vec in (j,E,Q)]==[g,8*g,12*g]
    print('implicit, weight 3',q)

def resultant(first,second):
    A,B,C=first
    D,E,F=second
    return ((A*F-D*C)**2-4*(A*E-D*B)*(B*F-E*C))%13
if __name__=='__main__':
    initial()
    checkpoint(10)
    checkpoint(0)
    T=(1,8,12)
    assert [resultant(r,T)for r in ((6,10,6),(1,6,0),(0,1,0))]==[3,10,9]
    print("leading resultants: 3,10,9")

