import NLA.MF01.LastSingularA

open Polynomial
namespace MF01.LastGate
open ParamCheck.Singular Relations
variable {F : Type*} [Field F] [CharP F 13] {U : F[X]} {w x N : F}

lemma param_coupled (hu : Centered U) (hw : w≠0)
    (hb : U.coeff 2= -3*w^2) (hx : x=U.coeff 3/w^3)
    (hr : Relations (-3) x (U.coeff 4/w^4) (U.coeff 5/w^5) (U.coeff 6/w^6) 1 1) :
    Coupled (P x) U w (den x) := by
  obtain ⟨hd,he,hf⟩ := hr.through_den
  have hd' := (div_eq_iff (pow_ne_zero 4 hw)).mp (by rw [mul_div_assoc]; exact hd :
    den x*U.coeff 4/w^4=3*x^4+4*x^3+3*x^2+2*x-6)
  have he' := (div_eq_iff (pow_ne_zero 5 hw)).mp (by rw [mul_div_assoc]; exact he :
    den x*U.coeff 5/w^5= -2*x^5+6*x^4+2*x^3-2*x^2+6*x)
  have hf' := (div_eq_iff (pow_ne_zero 6 hw)).mp (by rw [mul_div_assoc]; exact hf :
    den x*U.coeff 6/w^6= -4*x^5-x^4-6*x^3+2*x^2-6*x-6)
  have hx' := (eq_div_iff (pow_ne_zero 3 hw)).mp hx
  intro i
  rw [P,ParamCheck.expand_coeff]
  by_cases h : i≤6
  · have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rw [den] at hd' he' hf' ⊢
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [p,List.getD,ParamCheck.val,hu.start,hu.second,hb]
    all_goals first | ring1 | linear_combination (x^3+6*x^2-6)*hx' |
      linear_combination -hd' | linear_combination -he' | linear_combination -hf'
  have ho : p.length≤ i := by rw [show p.length=7 by decide];omega
  rw [List.getD,List.getElem?_eq_none ho,coeff_eq_zero_of_natDegree_lt
    (hu.degree.trans_lt (by omega : 6< i)),mul_zero]
  simp [ParamCheck.val]

omit [CharP F 13] in
lemma coupled_first (hc : Coupled (P x) U w N) (hw : w≠0)
    (h : 6*(U^5).coeff 20+7*w*(U^5).coeff 19-3*w^2*(U^5).coeff 18=0) :
    6*(P x^5).coeff 20+7*(P x^5).coeff 19-3*(P x^5).coeff 18=0 := by
  apply mul_right_cancel₀ (pow_ne_zero 20 hw)
  linear_combination 6*(hc.powers 5 20)+7*w*(hc.powers 5 19)-
    3*w^2*(hc.powers 5 18)+N^5*h

omit [CharP F 13] in
lemma coupled_second (hc : Coupled (P x) U w N) (hw : w≠0)
    {l : F} (h17 : (U^7).coeff 17=l*(U^7).coeff 4)
    (h18 : (U^7).coeff 18=l*(U^7).coeff 5) :
    (P x^7).coeff 17*(P x^7).coeff 5-(P x^7).coeff 18*(P x^7).coeff 4=0 := by
  apply mul_right_cancel₀ (pow_ne_zero 22 hw)
  rw [sub_mul,show (P x^7).coeff 17*(P x^7).coeff 5*w^22=
    ((P x^7).coeff 17*w^17)*((P x^7).coeff 5*w^5) by ring,
    show (P x^7).coeff 18*(P x^7).coeff 4*w^22=
    ((P x^7).coeff 18*w^18)*((P x^7).coeff 4*w^4) by ring,
    hc.powers 7 17,hc.powers 7 5,hc.powers 7 18,hc.powers 7 4,h17,h18]
  ring

end MF01.LastGate
