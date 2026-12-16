"""Ordinary case k=1, L4=0. Saturated input and an independent substitution."""
from ordinary27_columns import cases,write13,wt
from audit_ordinary27_quad import check1
import subprocess
if not __debug__:raise RuntimeError('enable assertions')
def run(k,D,order):
 items=cases(k,'quad_high')
 path='tmp/quad%d0.txt'%k
 write13(path,items,wt)
 cmd=['tmp/read13.exe',path,'6',str(D),'1','123456',str(len(order)),'eg:'+order]
 rows=subprocess.check_output(cmd,text=True).splitlines()
 for s in rows:print(k,s,flush=True)
 return rows
def case1():
 rows=run(1,42,"060500")
 point=check1()
 assert "point at weight 6 "+" ".join(map(str,point)) in rows
 assert rows[-1]=="weight 42 columns 41023 codimension at most 1"
 print("L4=0 excluded for k=1")
if __name__=='__main__':case1()

