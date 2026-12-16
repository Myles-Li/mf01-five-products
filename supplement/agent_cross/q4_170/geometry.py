"""Checks of the projection, boundary lengths and choice T=6."""
from local import *
from separation import check,specialized
def main():
 assert F[9].derivative(6)==8*z**3+12*z*z*a+11*z*a*a+6*z*b+10*a**3+3*a*b+2*c
 assert F[18].subs(dict.fromkeys(('z','a','b','c','e'),0))==6*d**3*g+8*g**3
 assert square(1,0)==5
 assert check(1,0)[6]==0
 print('boundary projection degrees',[f.degrees()[0]for f,h in specialized(1,0)])
 V=local()
 A=x*x*((4*t+3)*p**3+(2*t+6)*p*p*x+6*p*x*x+4*x**3)
 B=(5*t*t+7*t)*p**4+(10*t+10)*p**3*x+(9*t+2)*p*p*x*x+6*p*x**3+12*x**4
 assert not trunc(V[17]-A,0,9)
 assert not trunc(V[21]-9*V[17],0,9)
 assert V[25]-3*V[21]+8*V[17]==A*B
 print('three identities modulo (p,z)^12 verified symbolically')
 for mode,center,m in [('origin',1,59),('slice',6,52),('rank',1,76),('rank',6,76)]:
  name=base/f'probe_1_0_{mode}_{center}.log'
  if '--run' in sys.argv:profile(1,0,mode,m,center)
  # The two first preliminary logs predate the suffix for the center.
  if not name.exists():name=base/f'probe_1_0_{mode}.log'
  table=[int(t.split()[2])for t in name.read_text().splitlines()if 'dim_bound'in t]
  assert len(table)==m+1
  if mode=='origin':assert sum(table)==2298 and table[45:]==[2,3,2,4]*3+[2,3,2]
  if mode=='slice':assert sum(table)==9005 and not any(table[-6:])
  if mode=='rank':assert table[75]==(463 if center==1 else 296)
  print(mode,center,m,table[-8:])
if __name__=='__main__':main()
