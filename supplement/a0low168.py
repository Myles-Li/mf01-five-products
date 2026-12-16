from a0q168 import *
def low(R,path='tmp/a0trial.log'):
    eq=[]
    for line in open(path):
        if not line.startswith('derived '):continue
        d,n,*words=map(int,line.split()[1:])
        assert n*2==len(words)
        H={}
        for m,c in zip(words[::2],words[1::2]):
            x=tuple((m>>(7*(7-i)))%128 for i in range(8))
            assert sum(u*w for u,w in zip(x,weights[1:]))==d and x not in H
            H[x]=c
        eq.append(R.from_dict(H))
    return eq
if __name__=='__main__':
    R,A,_=equations()
    A=A[:6]+low(R)
    print(len(A))
    run(A,75,'5757','tmp/a0fall168.exe','tmp/a0b')
