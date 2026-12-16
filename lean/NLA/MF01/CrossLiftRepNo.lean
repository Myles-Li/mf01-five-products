import NLA.MF01.CrossLiftRepCert

open Polynomial
namespace MF01.LastGate.CrossLift.Repeated
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r y z : F} {B S D L E : F[X]}

lemma no (h : u.Vanish r y) (hr : r≠0) : False := by
  have hh : ev r y 0 dh=0 := (Form.same r y 0 dh_eq).symm.trans h.dep
  have ha : ev r y 0 da=0 := (Form.same r y 0 da_eq).symm.trans h.fst
  have hl : ev r y 0 dl=0 := (Form.same r y 0 dl_eq).symm.trans h.snd
  have hs : ev r y 0 ds=0 := (Form.same r y 0 ds_eq).symm.trans h.fst'
  have hg := Form.same r y 0 generic_cert
  simp only [ev_add,ev_mul,ev_sub,ev_pow,ev_X₁,ev_one,hh,ha,hl,mul_zero,add_zero] at hg
  have hx : r-1=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero 18 hn) hg.symm
  have he := Form.same r y 0 special_cert
  simp only [ev_add,ev_mul,ev_sub,ev_X₁,ev_one,hh,hs,hx,mul_zero,add_zero] at he
  exact zero_ne_one he

lemma matches_model (r y : F) :
    (X+C (1:F))^2*(X+C r)=poly r y u.d ∧
    (X+C (1:F))*(X+C r)^7=poly r y u.b := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have hd := Form.same (f (C r)) (f (C y)) (f X) cubic
  have hb := Form.same (f (C r)) (f (C y)) (f X) octic
  rw [eval_stk,ev_mul,ev_pow,ev_add,ev_add,ev_X₁,ev_X₃,ev_one] at hd
  rw [eval_stk,ev_mul,ev_pow,ev_add,ev_add,ev_X₁,ev_X₃,ev_one] at hb
  constructor
  · apply IsFractionRing.injective F[X] K
    change f _=f _
    rw [map_mul,map_pow,map_add,map_add,map_one,map_one,hd]
  apply IsFractionRing.injective F[X] K
  change f _=f _
  rw [map_mul,map_pow,map_add,map_add,map_one,map_one,hb]

lemma octic_eq (h : Face z D S B L E) (hd : D=(X+C (1:F))^2*(X+C r)) :
    B=(X+C (1:F))*(X+C r)^7 := by
  let A := (X+C (1:F))*(X+C r)^7
  have hm : A.Monic := (monic_X_add_C 1).mul ((monic_X_add_C r).pow 7)
  have ht : A.natDegree=8 := by
    rw [show A=_ from rfl,(monic_X_add_C 1).natDegree_mul ((monic_X_add_C r).pow 7),
      natDegree_X_add_C,natDegree_pow,natDegree_X_add_C]
  have he := hm.coeff_natDegree
  rw [ht] at he
  have hn : B+A≠0 := by
    intro hh
    have hk := congrArg (fun p : F[X] => p.coeff 8) hh
    rw [coeff_add,h.rows.topB,he,coeff_zero,one_add_one_eq_two] at hk
    exact two_unit13 hk
  have hj := h.j_repeated hd
  rw [h.sq_root] at hj
  have h2 : (B+A)*(B-A)=0 := by
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    rw [← sq_sub_sq,show A=_ from rfl,mul_pow,← pow_mul,show 7*2=13+1 by decide,
      pow_succ (X+C r) 13,add_pow_char _ _ 13,← map_pow]
    rw [hd] at hj
    linear_combination hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn)

lemma normalized {α β : F} {T J : F[X]} (h : Face z D S B L E)
    (hg : Necessary z D B α β T J) (hd : D=(X+C (1:F))^2*(X+C r))
    (hr : r≠0) : False := by
  obtain ⟨dm,bm⟩ := matches_model r (z^2)
  exact no (u.vanish (hd.trans dm) ((octic_eq h hd).trans bm) square eleven pascal_eq
    hg h.unit h.degree.le h.rows.degB h.rows.topB) hr

end MF01.LastGate.CrossLift.Repeated
