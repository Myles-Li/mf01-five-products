"""Boundary certificates for the parallel (12,14) branch.
Compile par54.exe and dblwatch.exe as described in PARALLEL168.md.
"""
import tempfile
from parallel168 import raw,weights,write13,subprocess,sys,HERE


def cases():
    R,F,j,e,q,A,B,C=raw()
    a,b,c,d,f,h,v,u,g=R.gens()
    start=F+[A,B]
    yield "a",start+[C,a],False,58,"6868","variable 8 unit at weight 19"
    yield "j12",F+[j[0],j[1],C],True,49,"60","zero at 49 exponents (a,v,u,g) 4 1 0 2"
    yield "j1",F+[j[0],e[0],q[0]],True,48,"686","zero at 47 exponents (a,v,u,g) 2 1 0 2"
    yield "N",F+[X[1]-2*a*X[0]for X in (j,e,q)],True,48,"686","zero at 37 exponents (a,v,u,g) 5 0 1 1"
    yield "b2",start+[F[0].derivative("v")],False,60,"6868","variable 8 unit at weight 19"
    yield "b4",start+[b+4*a*a],False,59,"6868","variable 8 unit at weight 38"
    yield "c",start+[F[0].derivative("h")],False,59,"6868","variable 8 unit at weight 57"


def run(selected=()):
    with tempfile.TemporaryDirectory(dir=HERE,prefix="pa168_") as td:
        for tag,S,watch,D,order,last in cases():
            if selected and tag not in selected:continue
            path=td+"/"+tag+".in"
            write13(path,S,weights)
            exe=HERE/("dblwatch.exe" if watch else "par54.exe")
            if watch:assert tag!="a"
            else:assert set(order)<=set("68")
            args=[exe,path,"8",str(D),"1","234567dj",str(len(order)),"uv:"+order]
            z=subprocess.run(args,capture_output=True,text=True,check=True,
                             creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
            lines=z.stdout.splitlines()
            print(tag,len(S),[line for line in lines if line.startswith("pass")],lines[-1],flush=True)
            assert lines[-1]==last


if __name__=="__main__":
    run(sys.argv[1:])
