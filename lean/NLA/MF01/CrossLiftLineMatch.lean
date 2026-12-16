import NLA.MF01.CrossLiftFinite
import NLA.MF01.CrossLiftDiscNo

open Polynomial
namespace MF01.LastGate.CrossLift.Simple
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r y z : F} {B D S L E : F[X]}

omit [CharP F 13] in
lemma poly_deg (r y : F) (a : Tables) (n : ℕ) (h : a.length≤n+1) :
    (poly r y a).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [poly_coeff,cf,List.getD,List.getElem?_eq_none (by rw [List.length_map];omega)]
  exact ev_zero _ _ _

lemma cubic_match (r y : F) :
    X^3+X^2+C r*X+C (-2-4*r)=poly r y u.d := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have hd := Form.same (f (C r)) (f (C y)) (f X) cubic
  have e2 : ev (f (C r)) (f (C y)) (f X) 2=2 := ev_num _ _ _ 2
  have e4 : ev (f (C r)) (f (C y)) (f X) 4=4 := ev_num _ _ _ 4
  simp only [eval_stk,ev_add,ev_sub,ev_mul,ev_pow,ev_neg,e2,e4,ev_X₁,ev_X₃] at hd
  apply IsFractionRing.injective F[X] K
  change f _=f _
  simp only [map_add,map_mul,map_pow,map_sub,map_neg,map_ofNat]
  exact hd

lemma octic_match (r y : F) :
    poly r y u.b^2=X^13*poly r y u.d+poly r y low := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have hb := Form.same (f (C r)) (f (C y)) (f X) octic
  simp only [ev_add,ev_mul,ev_pow,ev_X₃,eval_stk] at hb
  apply IsFractionRing.injective F[X] K
  change f _=f _
  rw [map_pow,map_add,map_mul,map_pow]
  exact hb

lemma matches_model (h : Face z D S B L E)
    (ha : D.coeff 2=1) (hb : D.coeff 1=r)
    (hc : D.coeff 0= -2-4*r) (y : F) :
    D=poly r y u.d ∧ B=poly r y u.b := by
  have hd : D=poly r y u.d := by
    rw [cubic_eq h.monic h.degree,ha,hb,hc,map_one,one_mul,cubic_match]
  refine ⟨hd,?_⟩
  let A := poly r y u.b
  have ht : A.coeff 8=1 := by
    rw [show A=_ from rfl,poly_coeff]
    change ev r y 0 (table [[1]])=1
    simp [table,row,ev]
  have hm : (B+A).natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le h.rows.degB (poly_deg r y u.b 8 (by decide)))
    (by rw [coeff_add,h.rows.topB,ht,one_add_one_eq_two];exact two_unit13)
  have he : A^2=S+poly r y low := by rw [h.sq_root,hd];exact octic_match r y
  have hw : (B^2-A^2).natDegree≤6 := by
    rw [he,← sub_sub]
    exact (natDegree_sub_le _ _).trans (max_le h.rows.degJ (poly_deg r y low 6 (by decide)))
  change B=A
  by_contra hn
  rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(B+A).natDegree))
    (sub_ne_zero.mpr hn),hm] at hw
  omega

end MF01.LastGate.CrossLift.Simple
