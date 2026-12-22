from system import *
import re
s="""import Rows176
namespace MF01.Fibre
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]
def badPoint (F : Type*) [Field F] : Pt F := ⟨12,1,9,6,8⟩
"""
vs={'s':[1,1,11,10,2,2,5,12,5,4,4,11,8,7,8,3,8],'b':[1,7,7,8,5,1,0,11,9],'l':[7,5,12,5]}
for v,arr in vs.items():
 s+=f'def point{v} (F : Type*) [Field F] : ℕ → F\n'
 for i,x in enumerate(arr):s+=f'  | {i} => {x}\n'
 s+='  | _ => 0\n'
s+="""
theorem survives (F : Type*) [Field F] [CharP F 13] :
    Eqns 7 (badPoint F) (points F) (pointb F) (pointl F) := by
  have hn : (13:F)=0 := by simpa using CharP.cast_eq_zero F 13
  constructor
"""
for n,(r,f) in terms.items():
 expr=r.f.replace('(↑T : F)','7').replace('^','**')
 for v,x in zip('zcdeg',[12,1,9,6,8]):expr=expr.replace('p.'+v,str(x))
 for v,arr in vs.items():
    for i,x in enumerate(arr):expr=expr.replace(f'({v} {i})',str(x))
 assert re.fullmatch(r'[0-9()*+ ]+',expr)
 delta=eval(expr,{'__builtins__':{}})-(vs[n[0]][int(n[1:])] if n[0] in vs else 0)
 assert delta%13==0
 s+='  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]\n    linear_combination '+str(delta//13)+' * hn\n'
s+="""
theorem nonzero (F : Type*) [Field F] [CharP F 13] :
    (badPoint F).z≠0 ∧ (badPoint F).g≠0 ∧ (badPoint F).z+1=0 := by
  have hg := (CharP.cast_eq_zero_iff F 13 8).not.mpr (by decide)
  simp [badPoint,neg12,show (8:F)≠0 by simpa using hg]
#print axioms survives
#print axioms nonzero
end MF01.Fibre
"""
Path('Negative.lean').write_text(s,encoding='utf8',newline='\n')
