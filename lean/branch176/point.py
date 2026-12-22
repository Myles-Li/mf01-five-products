"""Derive the last-gate contradiction by the actual 6, 5 and 3/4 rows."""
from system import *
import re
out=[]
line=out.append
line("""import Rows176
import Point7
namespace MF01.Fibre
open Polynomial
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]
theorem cornerImpossible {p : Pt F} {S U L E : F[X]} (h : FullRows (output 7 p) S U L E)
    (hz : p.z= -1) (hg : p.g≠0) : False := by
  have hp : FullRows (output (↑(7:ℕ)) p) S U L E := by simpa using h
  have a := equations (T:=7) hp.toSix
  obtain ⟨hc,hd,he,hg'⟩ := cornerChecked.force a hz hg
  have hn : (13:F)=0 := by simpa using CharP.cast_eq_zero F 13
  have hz' : p.z=12 := hz.trans neg12.symm
  have s0 := h.topS
  have b0 := h.topB
  have l4 := h.zeroL""")
refs={'p.z':('hz\'',12),'p.c':('hc',1),'p.d':('hd',9),'p.e':('he',6),'p.g':("hg'",8)}
values={'s':[1],'b':[1],'l':[]}
dim={'s':16,'b':8,'l':4}
for name,(r,target) in list(terms.items())[:28]:
    v,i=name[0],int(name[1:])
    var={'s':'S','b':'U','l':'L'}[v]
    expr=r.f.replace('(↑T : F)','7').replace('^','**')
    use=[]
    for token,(ref,value) in refs.items():
        if token in expr:
            use.append(ref)
            expr=expr.replace(token,str(value))
    assert re.fullmatch(r'[0-9()*+ ]+',expr),expr
    x=eval(expr,{'__builtins__':{}})
    line(f'  have {name} : {var}.coeff {dim[v]-i} = {x%13} := by')
    line(f'    have hh := a.{name}')
    line('    simp only [Nat.reduceSub,Nat.cast_ofNat,'+','.join(use)+'] at hh')
    line(f'    linear_combination -hh + {x//13} * hn')
    refs[target]=(name,x%13)
    values[v].append(x%13)
s,u,l=[values[v][::-1] for v in 'sbl']
l=[0]+l
def conv(x,y,k):return sum(a*y[k-i] for i,a in enumerate(x) if 0<=k-i<len(y))
for i in range(5,9):line(f'  have lz{i} := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < {i}))')
E0={}
for i in [3,4,5,6,8]:
    x=conv(s,s,i)-conv(u,l,i)
    E0[i]=x%13
    line(f'  have e{i} : E.coeff {i} = {x%13} := by')
    line(f'    have hh := congrArg (fun R : F[X] => R.coeff {i}) hp.quotient')
    line('    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh\n    norm_num [sq,cmul,Finset.sum_range_succ,'+
        ','.join([f'{v}{k}'for v in dim for k in range(dim[v]+1)]+['lz5','lz6','lz7','lz8'])+'] at hh')
    line(f'    linear_combination -hh + ({x//13}) * hn')

line('''  obtain ⟨u,v,hu,hv⟩ := h.root
  unfold LastRoot at hv
  have h6 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<5))
  have h3 := hv.skew''')
def proj(i):return (conv(u,u,i)-s[i],-2*E0[i],conv(l,l,i))
def vec(i):return [a-u[i]*b for a,b in zip(proj(i),proj(8))]
M=[vec(6),vec(5),[2*a-u[7]*b for a,b in zip(vec(3),vec(4))]]
for i,co in zip([6,5,3],M):
    line('  norm_num [rem8,lastForm,coeff_C_mul,coeff_sub,coeff_add,sq,cmul,Finset.sum_range_succ,'+
        ','.join([f'{v}{k}'for v in dim for k in range(dim[v]+1)]+['lz5','lz6','lz7','lz8','e3','e4','e5','e6','e8'])+f'] at h{i}')
    a,b,c=co
    line(f'  have r{i} : {a%13}*u^2+{b%13}*u*v+{c%13}*v^2=0 := by')
    line(f'    linear_combination h{i} - (({a//13})*u^2+({b//13})*u*v+({c//13})*v^2)*hn')
from flint import nmod_mat
inv=nmod_mat(M,13).inv()
for k,var in [(0,'u'),(2,'v')]:
    co=[int(inv[k,i]) for i in range(3)]
    a,b,c=[sum(x*(y[i]%13) for x,y in zip(co,M))//13 for i in range(3)]
    line(f'  have zero{var} : {var}^2=0 := by')
    line(f'    linear_combination {co[0]}*r6+{co[1]}*r5+{co[2]}*r3-({a}*u^2+{b}*u*v+{c}*v^2)*hn')
line('''  exact hu.elim (fun h => h (eq_zero_of_pow_eq_zero zerou)) (fun h => h (eq_zero_of_pow_eq_zero zerov))
end MF01.Fibre''')
print('z=-1 final rows',M, nmod_mat(M,13), 'det',nmod_mat(M,13).det())
Path('Last7.lean').write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
