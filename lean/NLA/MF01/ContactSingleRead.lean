import NLA.MF01.ContactSingleModel

/-! Interpret the cross product and the combined quotient and remainder.
The evaluations are polynomial identities over arbitrary fields of
characteristic 13, with X represented in the fraction field. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Single
open Digits13 Digits13.Form CrossLift
variable {F K : Type*} [Field F] [Field K] (a b : F) (f : F[X] →+* K)

lemma read_cf (t : Tables) (i : ℕ) :
    ev (f (C a)) (f (C b)) (f X) (cf t i)=f (C ((poly a b t).coeff i)) := by
  rw [poly_coeff,cf,List.getD,List.getElem?_map]
  cases t[i]? with
  | none => simp
  | some u =>
    have h := eval_table a b (f.comp C) (f X) u
    exact h

namespace Model
variable (m : Model)
noncomputable def vals (p : Vec Tables) := p.fmap (poly a b)

lemma mix_read [CharP K 13] (p : Vec Tables) :
    ev (f (C a)) (f (C b)) (f X) (m.mix p)=
      f ((weight (poly a b m.b) (vals a b m.l) (vals a b m.e)).mix (vals a b p)) := by
  have he : ev (f (C a)) (f (C b)) (f X) 2=2 := ev_num _ _ _ 2
  simp only [mix,v,first,second,Vec.cross,Vec.fmap,ev_add,ev_mul,ev_sub,he,eval_stk,
    read_cf,weight,Vec.mix,vals,high,low,map_add,map_sub,map_mul,map_ofNat]

variable [CharP F 13]
lemma mixed (p : Vec Tables) (t : Tables) (h : Check (m.mix p) (stk t)) :
    (weight (poly a b m.b) (vals a b m.l) (vals a b m.e)).mix (vals a b p)=poly a b t := by
  let K := FractionRing F[X]
  let g : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (g.comp C) 13 (by decide)
  have hh := h.eq (g (C a)) (g (C b)) (g X)
  rw [mix_read,eval_stk] at hh
  exact IsFractionRing.injective F[X] K hh

lemma col_read (p : Tables) (i : ℕ) :
    ev a b 0 (m.col p i)=(rem8 (poly a b m.b) (poly a b p)).coeff i := by
  simp only [col,rem8,coeff_sub,coeff_C_mul,poly_coeff,ev_sub,ev_mul]

lemma last_read (p : Tables) :
    ev a b 0 (m.last p)=project (poly a b m.b) (poly a b p) .skew := by
  rw [last,ev_sub,ev_mul,ev_num,ev_mul,col_read,col_read,project,poly_coeff]

lemma tests {S : F[X]} (hs : poly a b m.b^2-S=poly a b m.k)
    (hq : poly a b m.sumL^2=poly a b m.q)
    (hp : Pass S (poly a b m.b) (poly a b m.sumL) (poly a b m.sumE)) :
    ev a b 0 m.det=0 ∧ ev a b 0 m.res=0 := by
  have h := hp.end_tests
  have h4 : ev a b 0 4=4 := ev_num _ _ _ 4
  simp only [det,res,equation,terminal,ev_add,ev_sub,ev_mul,ev_pow,h4,last_read,col_read,
    det3,resultant2,rows,hs,hq,project] at h ⊢
  exact h

end Model
end MF01.LastGate.ContactLift.Single
