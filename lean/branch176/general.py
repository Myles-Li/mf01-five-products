"""Produce the same six rows with unrestricted T, plus three last-gate rows."""
from system import *
def series(x,y,k):return termsum(x,y,k)
# j, e, q in reverse order, starting at X^8.
J=[series(B,B,8+i)-S[8+i] for i in range(6)]
R=[series(S,S,24+i)-series(B,L,4+i) for i in range(6)]
W2=[series(L,L,i) for i in range(6)]
proj=lambda x,i:x[i]-x[0]*B[i]
triple=lambda x:[proj(x,2),proj(x,3),2*proj(x,5)-B[1]*proj(x,4)]
# Coefficients in u², uv, v².
cols=[triple(J),[12*(2*x) for x in triple(R)],triple(W2)]
rows=list(zip(*cols))
if __name__=='__main__':
    e=Path('System176.lean').read_text(encoding='utf8')
    e=e[e.index('structure Eqns'):e.index('structure Audit')].replace('(T : ℕ)','(T : F)').replace('(↑T : F)','T')
    old=Path('Rows176.lean').read_text(encoding='utf8')
    h=old[:old.index('noncomputable def quintic')].replace('import System176','import Rows176').replace('namespace MF01.Fibre','namespace MF01.Fibre.General')
    r=old[old.index('lemma expansion'):old.index('end MF01.Fibre')].replace('(T : ℕ)','(T : F)').replace('{T : ℕ}','{T : F}').replace('(↑T : F)','T')
    # The projected forms are derived without using any coordinate elimination.
    add=[]
    pr=add.append
    pr('structure Last (s b l : ℕ → F) (u v : F) : Prop where')
    for i,(x,y,z0) in enumerate(rows):pr(f'  r{i} : {x.f}*u^2+{y.f}*u*v+{z0.f}*v^2=0')
    pr("""
theorem last {T : F} {p : Pt F} {S U L E : F[X]}
    (h : FullRows (output T p) S U L E) :
    ∃ u v, (u≠0 ∨ v≠0) ∧ Last (fun i => S.coeff (16-i)) (fun i => U.coeff (8-i))
        (fun i => L.coeff (4-i)) u v := by
  obtain ⟨u,v,hu,hv⟩ := h.root
  unfold LastRoot at hv
  have h6 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<5))
  have h3 := hv.skew
  refine ⟨u,v,hu,?_⟩""")
    for j in range(5,9):pr(f'  have lz{j} := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < {j}))')
    for i in (3,4,5,6,8):
        pr(f'  have ep{i} : (output T p).coeff {i}=0 := by')
        pr('    rw [expansion]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num')
        pr(f'  have e{i} : E.coeff {i} = (S*S).coeff {i} - (U*L).coeff {i} := by')
        pr(f'    have hh := congrArg (fun R : F[X] => R.coeff {i}) h.quotient')
        pr(f'    simp only [coeff_sub,coeff_add,ep{i},sq] at hh')
        pr('    linear_combination -hh')
    pr('  constructor')
    for i in (6,5,3):
        pr('  · simp only [rem8,lastForm,coeff_sub,coeff_add,coeff_C_mul,e3,e4,e5,e6,e8] at h'+str(i))
        pr('    norm_num [sq,cmul,Finset.sum_range_succ,h.topS,h.topB,h.zeroL,lz5,lz6,lz7,lz8] at h'+str(i))
        pr('    simp only [Nat.reduceSub,neg12]')
        pr('    linear_combination h'+str(i))
    pr('end MF01.Fibre.General')
    Path('General.lean').write_text(h+e+r+'\n'.join(add)+'\n',encoding='utf8',newline='\n')
