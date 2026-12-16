"""Three chart denominators for the ordinary k=1 reduction."""
from verify_ordinary27_zero import data_gen,root,write13,wt
import subprocess,sys
if not __debug__:raise RuntimeError('enable assertions')
plans={'h4':(41,'variable 5 unit at weight 5'),'co9':(46,'variable 6 unit at weight 12'),'a1unit':(46,'zero monomial exponents z,e,g 0 1 1')}
def inputs():
 T,F,L,J,E,q,P=data_gen(1)
 H=root(P,16)
 return {name:list(F.values())+[v]for name,v in zip(plans,[H[4],8*P[1]**2+2*P[2],P[1]])}
def check():
 eq=inputs()
 for name in sys.argv[1:] or plans:
  d,want=plans[name]
  path='tmp/'+name+'.txt'
  write13(path,eq[name],wt)
  out=subprocess.check_output(['tmp/down13.exe',path,'6',str(d),'1','123456','7','eg:0605600'],text=True).splitlines()
  for row in out:
   if 'dim_bound'not in row:print(name,row,flush=True)
  assert out[-1]==want
 print('Denominator checks OK')
if __name__=='__main__':check()
