import NLA.MF01.CrossLiftLine6
import NLA.MF01.CrossLiftLine10

open Polynomial
namespace MF01.LastGate.CrossLift.Lines
open Digits13 Digits13.Form

structure Certified (u : Model) (n : ℕ) (low : Tables) (l m s t : Form) : Prop where
  len : u.b.length≤9 ∧ cf u.b 8=row [1] ∧ low.length≤7
  cubic : test ⟨32,1,1⟩ 4 (X₃^3+X₃^2+OfNat.ofNat n*X₃-stk u.d)=true
  direct_eq : test ⟨32,1,1⟩ 13 (OfNat.ofNat n*X₃^11-2*X₃^12-stk u.v)=true
  square : test ⟨32,1,1⟩ 7 (stk u.d^2-stk u.m)=true
  pascal_eq : test ⟨32,1,6⟩ 114 (wForm*stk u.m-stk u.k)=true
  octic : test ⟨32,1,1⟩ 17 (stk u.b^2-(X₃^13*stk u.d+stk low))=true
  visible : test ⟨192,1,17⟩ 17 (l*u.q.first+m*u.q.second-X₂)=true
  fifth : test ⟨192,1,17⟩ 17 (s*u.h+t*u.a.1-X₂)=true

lemma six : Certified L6.u 6 L6.low L6.visible1 L6.visible2 L6.fifth1 L6.fifth2 :=
  ⟨⟨by decide,rfl,by decide⟩,L6.cubic,L6.direct_eq,L6.square,L6.pascal_eq,
    L6.octic,L6.visible_cert,L6.fifth_cert⟩

lemma ten : Certified L10.u 10 L10.low L10.visible1 L10.visible2 L10.fifth1 L10.fifth2 :=
  ⟨⟨by decide,rfl,by decide⟩,L10.cubic,L10.direct_eq,L10.square,L10.pascal_eq,
    L10.octic,L10.visible_cert,L10.fifth_cert⟩

variable {F : Type*} [Field F] [CharP F 13] {z x y : F} {D S B L E A : F[X]}
   {u : Model} {n : ℕ} {low : Tables} {l m s t : Form}

lemma nonzero_combo {u v p q : Form} (hz : z≠0)
    (he : test ⟨192,1,17⟩ 17 (u*p+v*q-X₂)=true)
    (hp : ev 0 (z^2) 0 p=0) (hq : ev 0 (z^2) 0 q=0) : False := by
  have hh := Form.same 0 (z^2) 0 he
  rw [ev_add,ev_mul,ev_mul,ev_X₂,hp,hq,mul_zero,mul_zero,add_zero] at hh
  exact pow_ne_zero 2 hz hh.symm

lemma Certified.matching (h : Certified u n low l m s t) (y : F) :
    X^3+X^2+C (n:F)*X=poly 0 y u.d ∧
      C (n:F)*X^11-C 2*X^12=poly 0 y u.v ∧
      poly 0 y u.b^2=X^13*poly 0 y u.d+poly 0 y low := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  have hd := Form.same (f (C 0)) (f (C y)) (f X) h.cubic
  have hv := Form.same (f (C 0)) (f (C y)) (f X) h.direct_eq
  have hb := Form.same (f (C 0)) (f (C y)) (f X) h.octic
  simp only [eval_stk,ev_add,ev_sub,ev_mul,ev_pow,ev_X₃,ev_nat _ _ _ n,
    ev_num _ _ _ 2] at hd hv hb
  have hin : Function.Injective f := IsFractionRing.injective F[X] K
  exact ⟨hin (by simpa only [map_add,map_mul,map_pow,map_natCast] using hd),
    hin (by simpa only [map_sub,map_mul,map_pow,map_natCast,map_ofNat] using hv),
    hin (by simpa only [map_add,map_mul,map_pow] using hb)⟩

lemma Certified.close (h : Certified u n low l m s t)
    (hr : Face z D S B L E) (hc : Checks z D B x y A)
    (ha : D.coeff 2=1) (hb : D.coeff 1=n) (hz : D.coeff 0=0) :
    x≠0 ∧ ¬Along D B A := by
  obtain ⟨hd,hv,ho⟩ := h.matching (z^2)
  have hD : D=poly 0 (z^2) u.d := by
    rw [cubic_eq hr.monic hr.degree,ha,hb,hz,map_one,one_mul,map_zero,add_zero,hd]
  have hm : D^2=poly 0 (z^2) u.m := by rw [hD,stk_pow _ _ h.square]
  refine u.blocked hc hm ?_ ?_ (by rw [hm,stk_mul_w _ _ h.pascal_eq])
    ⟨nonzero_combo hr.unit h.visible,nonzero_combo hr.unit h.fifth⟩
  · have ht : (poly 0 (z^2) u.b).coeff 8=1 := by
      rw [poly_coeff,h.len.2.1]
      simp [row,ev]
    apply octic_unique hr.rows.degB hr.rows.topB (Simple.poly_deg _ _ _ 8 h.len.1) ht
      (S:=S)
    · intro i hi
      exact sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans
        (coeff_eq_zero_of_natDegree_lt (hr.rows.degJ.trans_lt hi)))
    intro i hi
    rw [ho,hr.sq_root,hD,coeff_add,coeff_eq_zero_of_natDegree_lt
      ((Simple.poly_deg _ _ _ 6 h.len.2.2).trans_lt hi),add_zero]
  rw [direct,hb,ha,mul_one,hv]

end MF01.LastGate.CrossLift.Lines
