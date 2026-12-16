"""Exploratory rank test only, not an exclusion. See RESEARCH.md."""
import subprocess
from ordinary27_columns import columns,extras,degree,write13,wt
def deficient(k):
 T,M,B,F,L,J,E,q=columns(k)
 r,_,s,t=L;c=B[1]/2
 p=(B[2]-c*c)/2
 b=(B[3]-2*c*p)/2
 u=B[2]+B[1]*c+p
 v=B[3]+B[2]*c+B[1]*p+b
 reduced=[[m[0],m[1]+u*m[2]+v*m[3],J[0]*m[2]+(J[1]+c*J[0])*m[3],m[4]]for m in M]
 D=J[0]*(t-r*b+c*(s-r*p))-J[1]*(s-r*p)
 X=J[0]*E[1]-J[1]*E[0]
 vals=extras(T,reduced,35)
 print(k,'minor weights',sorted(degree(f)for f in vals))
 return list(F.values())+[D,X]+vals

if __name__=="__main__":
 essential=deficient(1)
 for i,U in enumerate([essential[:7],essential[:7]+[f for f in essential[8:]if degree(f)==33]]):
  path='tmp/deficit1%d.txt'%i
  write13(path,U,wt)
  print(len(U),subprocess.check_output(["tmp/frobrank.exe",path,"6","33","1","123456"],text=True).splitlines()[-1])

