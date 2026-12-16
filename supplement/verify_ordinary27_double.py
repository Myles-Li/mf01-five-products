"""Exclude L2=p L4 and L1=b L4. One branch at a time, exact arithmetic."""
import argparse,subprocess
from ordinary27_columns import cases,write13,wt
if not __debug__:raise RuntimeError('enable assertions')
plans={
 1:("shift13",36,"060560000","zero monomial exponents z,e,g 0 0 1"),
 2:("limit13",40,"0605000","unit at weight 1"),
 3:("limit13",40,"0605000","unit at weight 1"),
}
def check(k):
 prog,d,order,expected=plans[k]
 path="tmp/doubleplus"+str(k)+".txt"
 eq=cases(k,"double")
 write13(path,eq,wt)
 assert len(eq)==(37,42,35)[k-1]
 cmd=["tmp/"+prog+".exe",path,"6",str(d),"1","123456",str(len(order)),"eg:"+order]
 result=subprocess.check_output(cmd,text=True).splitlines()
 for line in result:print(k,line,flush=True)
 assert result[-1]==expected
if __name__=="__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("ks",nargs="*",type=int)
 opt=parser.parse_args()
 for k in opt.ks or plans:check(k)
 print("Double-zero exclusions OK",opt.ks or list(plans))

