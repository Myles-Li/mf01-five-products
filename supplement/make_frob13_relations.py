"""Find explicit multipliers for the depressed chart. Discovery only.
Uses weighted, reversed variable order. The checker will not use any of
these routines, basis validity, pair selection or previous rank code.
"""
from image_actions import data,wd,depressed
from flint import nmod_mpoly_ctx,ctx
import heapq,time,os,gzip,json
if not __debug__:raise RuntimeError("assertions required")
ctx.threads=1
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
U=nmod_mpoly_ctx.get(tuple('ufedcb'),13,ordering='degrevlex')
def inflate(m):return tuple(i*w for i,w in zip(m,wd))[::-1]
def deflate(m):
    v=tuple(int(i//w) for i,w in zip(m[::-1],wd))
    assert inflate(v)==m
    return v
def lift(v):return U.from_dict({inflate(m):int(c) for m,c in v.to_dict().items()})
def pack(v):return [[*deflate(m),int(c)] for m,c in v.to_dict().items()]
def mono(m):return U.from_dict({m:1})
def minus(x,y):return tuple(a-b for a,b in zip(x,y))
def divides(t,x):return all(a<=b for a,b in zip(t,x))
R,F,*_=depressed()
seed=lift(F[19])**3
base=[lift(F[k]) for k in (9,17,18,21,25)]
B=[];lm=[];D=[];pairs=[];done=set()
zero=U.constant(0)
def push(p,link):
    a=pow(int(p.leading_coefficient()),-1,13)
    p=p*a
    i=len(B)
    B.append(p)
    D.append({j:v*a for j,v in link.items() if v})
    m=p.monoms()[0]
    for j,n in enumerate(lm):
        l=tuple(map(max,zip(m,n)))
        if sum(l)>83:continue
        if sum(l)==sum(n)+sum(m):
            done.add((j,i))
        else:heapq.heappush(pairs,(sum(l),j,i,l))
    lm.append(m)
def reduce(p,link):
    while p:
        changed=False
        for i,b in enumerate(B):
            q,r=divmod(p,b)
            if q:
                link[i]=link.get(i,zero)-q
                p=r
                if not p:return p
                changed=True
        if not changed:break
    return p
def prepare():
    for i,p in enumerate(base):
        link={-i-1:U.constant(1)}
        r=reduce(p,link)
        if r:push(r,link)
    count=0
    while pairs:
        w,i,j,l=heapq.heappop(pairs)
        done.add((i,j))
        if any(k!=i and k!=j and divides(t,l) and tuple(sorted((i,k))) in done and tuple(sorted((j,k))) in done for k,t in enumerate(lm)):continue
        link={i:mono(minus(l,lm[i])),j:-mono(minus(l,lm[j]))}
        r=reduce(link[i]*B[i]+link[j]*B[j],link)
        count+=1
        if r:
            push(r,link)
            if len(B)%25==0:print('degree',w,'basis',len(B),'pairs',count,'elapsed',round(time.monotonic()-start,2),flush=True)
    print('basis',len(B),'pairs',count,flush=True)
def witness(goal):
    link={}
    r=reduce(-goal,link)
    assert not r,('unreduced',len(r))
    for i in reversed(range(len(B))):
        q=link.pop(i,zero)
        if q:
            for j,v in D[i].items():link[j]=link.get(j,zero)+q*v
    res=[link.get(-i-1,zero) for i in range(5)]
    assert sum((x*y for x,y in zip(res,base)),zero)==goal
    return res
if __name__=='__main__':
    start=time.monotonic()
    prepare()
    out=[]
    for m,row in data("depr3")[-1].items():
        v=mono(inflate(m))-U.from_dict({inflate(t):c for t,c in row.items()})
        cert=witness(seed*v)
        print('relation',m,'terms',sum(map(len,cert)),'seconds',round(time.monotonic()-start,2),flush=True)
        out.append([pack(x) for x in [v,*cert]])
    with gzip.open("frob13_relations.json.gz","wt",encoding="ascii") as f:
        json.dump(out,f,separators=(',',':'))
