import NLA.MF01.ContactCubicData
import NLA.MF01.ContactLiftTail

/-! Evaluate the coefficient identities in the fraction field of F[X].
The determinant and the two linear constraints are then read in F. -/
open Polynomial
namespace MF01.LastGate.ContactLift
open Digits13 Digits13.Form CrossLift
variable {F : Type*} [Field F] [CharP F 13] (a b : F)

noncomputable def cubic (a b : F) : F[X] := X^3+3*X^2+C a*X+C b

namespace Data

lemma octic : poly a b oct^2=T F*cubic a b+poly a b errorJ := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have h := Form.same (f (C a)) (f (C b)) (f X) read_oct
  have e3 : ev (f (C a)) (f (C b)) (f X) 3=3 := ev_num _ _ _ 3
  simp only [tf,df,ev_add,ev_mul,ev_sub,ev_pow,ev_one,ev_X₃,ev_X₂,ev_X₁,eval_stk,e3] at h
  apply IsFractionRing.injective F[X] K
  change f _=f _
  simp only [T,cubic,map_pow,map_add,map_sub,map_one,map_mul,map_ofNat]
  exact h

lemma divideJ : J F=poly a b oct*poly a b quot+poly a b err := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have h := Form.same (f (C a)) (f (C b)) (f X) read_quot
  simp only [tf,ev_add,ev_mul,ev_sub,ev_pow,ev_one,ev_X₃,eval_stk] at h
  apply IsFractionRing.injective F[X] K
  change f _=f _
  simp only [J,T,map_pow,map_add,map_sub,map_one,map_mul]
  exact h

omit [CharP F 13] in
lemma length_bound (p : Tables) {n : ℕ} (h : p.length≤n+1) : (poly a b p).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [poly_coeff,cf,List.getD,List.getElem?_eq_none (by rw [List.length_map];omega)]
  exact ev_zero _ _ _

lemma read_col (p : Tables) (i : ℕ) :
    ev a b 0 (col p i)=(rem8 (poly a b oct) (poly a b p)).coeff i := by
  simp only [col,rem8,coeff_sub,coeff_C_mul,poly_coeff,ev_sub,ev_mul]

lemma read_skew (p : Tables) :
    ev a b 0 (skew p)=project (poly a b oct) (poly a b p) .skew := by
  rw [skew,ev_sub,ev_mul,ev_num,ev_mul,read_col,read_col,project,poly_coeff]

lemma read_minor {S : F[X]} (hs : poly a b oct^2-S=poly a b errorJ) :
    let r := rows S (poly a b oct) (poly a b quot) (poly a b err)
    ev a b 0 minor=det3 (r .sixth) (r .fifth) (r .skew) := by
  have hq : poly a b quot^2=poly a b sq := stk_pow a b read_sq
  simp only [minor,ev_add,ev_mul,ev_sub,read_skew,read_col,det3,rows,hs,hq,project]

lemma exclude {S : F[X]} (hs : poly a b oct^2-S=poly a b errorJ)
    (hj : (poly a b oct^2-S).natDegree≤6)
    (h : Tail S (poly a b oct) (J F) (poly a b quot) (poly a b err)) : False := by
  have he := h.skewE
  have ht : ev a b 0 (col err 7)=0 := by
    rw [read_col,rem8,coeff_sub,coeff_C_mul,he,mul_comm,sub_self]
  have hf : ev a b 0 (cf errorJ 7)=0 := by
    rw [← poly_coeff,← hs]
    exact coeff_eq_zero_of_natDegree_lt (hj.trans_lt (by decide))
  have hd := (read_minor a b hs).trans h.det
  have hu := Form.same a b 0 unit
  simp only [ev_add,ev_mul,ht,hf,hd,mul_zero,zero_add,ev_one] at hu
  exact zero_ne_one hu

end Data
end MF01.LastGate.ContactLift
