"""Expand just the needed coefficients in the v1.1 Six interface."""
from system import *
s=[]; pr=s.append
pr("""import System176
import NLA.MF01.LastNine
import Mathlib.Tactic.LinearCombination
open Polynomial
namespace MF01.Fibre
variable {F : Type*} [Field F] [CharP F 13]
set_option maxHeartbeats 26000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable def quintic (a b c d e : F) : F[X] :=
  X^5+C a*X^4+C b*X^3+C c*X^2+C d*X+C e
noncomputable def output (T : F) (p : Pt F) : F[X] :=
  X^11*(X-C p.z)^16*quintic (1+2*p.z) (T+3*p.z^2) p.c p.d p.e +
    C p.g*(X^26-C (2*p.z^13)*X^13)
lemma neg12 : (12:F) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have hz := CharP.cast_eq_zero F 13
  norm_num at hz ⊢
  exact hz
lemma half {x y : F} (h : 2*y=x) : 7*x=y := by
  rw [← h,← mul_assoc,show (7:F)*2=1 by
    have hn := neg12 (F:=F)
    linear_combination hn,one_mul]

lemma expansion (T : ℕ) (p : Pt F) : output (T:F) p =""")
pr('  '+' +\n  '.join('C '+a.f+f' * X^{32-i}' for i,a in enumerate(P) if a.f!='0')+' := by')
pr("""  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : (X-C p.z)^16 = (X^13-C (p.z^13))*(X-C p.z)^3 := by
    rw [show 16=13+3 by decide,pow_add,sub_pow_char (p:=13),map_pow]
  rw [output,h,quintic]
  simp only [neg12,map_add,map_mul,map_one,map_zero,map_neg,map_ofNat,map_pow]
  ring

lemma cmul (f g : F[X]) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j * g.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k) i]

theorem equations {T : ℕ} {p : Pt F} {S U L E : F[X]}
    (h : Six (output (T:F) p) S U L E) :
    Eqns T p (fun i => S.coeff (16-i)) (fun i => U.coeff (8-i)) (fun i => L.coeff (4-i)) := by""")
for v,m,field in [('S',16,'S'),('U',8,'B'),('L',4,'L'),('E',8,'E')]:
 for i in range(m+1,33 if v=='S' else 17 if v=='U' else 13):
    pr(f'  have {v}{i} := coeff_eq_zero_of_natDegree_lt (h.deg{field}.trans_lt (by decide : {m} < {i}))')
for i,a in enumerate(P):
 if i==0:continue
 pr(f'  have p{i} : (output (T:F) p).coeff {32-i} = {a.f} := by\n    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num')
def hi(v,index):
 name=v+str(index)
 k=32-index if v=='G' else 16-index
 if v=='G' and k<=12:
    pr(f'  have {name} := congrArg (fun f : F[X] => f.coeff {k}) h.quotient')
 else:
    bound=12 if v=='G' else 6
    pr(f'  have {name} := coeff_eq_zero_of_natDegree_lt (h.deg{v}.trans_lt (by decide : {bound} < {k}))')
 names=(['h.topS',f'p{index}'] if v=='G' else ['h.topB'])+([f'S{j}'for j in range(17,k+1)] if v=='G' else [f'U{j}'for j in range(9,k+1)])
 if v=='G' and k<=12:
    names+=['h.topB','h.zeroL']+[f'{v1}{j}' for v1,m in [('U',8),('L',4),('E',8)]for j in range(m+1,k+1)]
 pr('  norm_num [coeff_sub,sq,cmul,Finset.sum_range_succ,'+','.join(names)+f'] at {name}')
for i in range(1,26):hi('G',i)
for i in range(1,10):hi('J',i)
pr('  constructor')
for n,(r,f) in terms.items():
 i=int(n[1:])
 v=n[:1]
 pr('  · '+('apply half\n    ' if v in 'sb' else '')+'norm_num only [Nat.reduceSub]')
 if v in 'sb':lin=f'{"G" if v=="s" else "J"}{i}'
 elif v=='l':lin='G'+str(i+20)
 elif v=='g':lin='G'+str(i)
 elif v=='j':lin='J9'
 elif v=='k' and i==21:
    pr('    have hh := half h.skewL\n    simp only [neg12]\n    linear_combination -hh')
    continue
 else:lin='G25 - U.coeff 7 * G24 + h.skewE'
 pr('    try simp only [neg12] at '+('G24 G25' if n=='k25' else lin)+' ⊢')
 pr('    linear_combination '+lin)
pr('end MF01.Fibre')
text='\n'.join(s)+'\n'
if slice2:
 text=text.replace('import System176','import SliceSystem').replace('MF01.Fibre','MF01.Fibre.Slice')
 text=text.replace('quintic (1+2*p.z) (T+3*p.z^2)','quintic 2 p.z').replace('(X-C p.z)','(X-C (1:F))').replace('C (2*p.z^13)','C (2:F)').replace('C (p.z^13)','C ((1:F)^13)')
 text=text.replace('set_option linter.unusedSimpArgs false','set_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false')
Path('SliceRows.lean' if slice2 else 'Rows176.lean').write_text(text,encoding='utf8',newline='\n')
