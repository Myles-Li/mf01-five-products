"""Compare two derivations for the departure coefficients and check saved inputs."""
from verify_ordinary180_pivot import short,minor,pivot_input
from verify_ordinary180_full import small_mat_test
from verify_ordinary180_j6 import inputs
from ordinary27_columns import columns,write13,wt
from verify_ordinary27_zero import prod
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")

def compare():
 T,F,L,J,E,q,P,h,B,V,rows=short()
 z,a,b,c,d,e,g=T.gens()
 c=B[1]/2
 V5=[z**0]
 for _ in range(5):V5=prod(V5,P[:8],2)
 def linear(n,i):
  return (n-2*i-6)*V[n-i] if i<=n else 0*z
 def entry(i):
  return sum(linear(n,i)*z**(4-n)for n in range(1,5))
 K=2*sum((3-j)*h[j]*z**(15-j)for j in range(5,16))
 fresh=[[r[0]*g*z**13]+r[1:]for r in rows]
 fresh.append([K*g*z**2,entry(1)+c*entry(2),entry(3),entry(4),entry(5)])
 old=columns(1)[1][:4]
 # Replace the four unknown G coefficients by the coordinates of G/B.
 alt=[[r[0],r[1]+(B[2]+c*B[1])*r[2]+(B[3]+c*B[2])*r[3]+(B[4]+c*B[3])*r[4],
       r[2]+B[1]*r[3]+B[2]*r[4],r[3]+B[1]*r[4],r[4]]for r in old]
 assert fresh[:2]==alt[:2] and fresh[3]==alt[3]
 assert all(not(alt[2][i]+V5[2]*fresh[0][i]+V5[1]*fresh[1][i]+fresh[2][i]) for i in range(5))
 assert minor(fresh,(1,2,3,4))==-minor(old,(1,2,3,4))
 weights=lambda f:sum(a*b for a,b in zip(f.monoms()[0],wt))
 assert weights(minor(rows,(2,3,4)))==6
 assert weights(minor(fresh,(1,2,3,4)))==9
 print("Two coefficient bases agree, including the row operation and minor signs.")
 return fresh

def compare_inputs():
 for name,forms in [('oneJ1',inputs()),('pivot1',pivot_input()),('smat1',small_mat_test(1))]:
  temp=Path('tmp')/('audit_'+name+'.txt')
  write13(temp,forms,wt)
  assert temp.read_bytes()==(Path('tmp')/(name+'.txt')).read_bytes()
  print(name,len(forms),"identical to elimination input")
if __name__=='__main__':
 import sys
 compare()
 if '--compare-inputs' in sys.argv:compare_inputs()
