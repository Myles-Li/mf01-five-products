import NLA.MF01.JetTriEvenPair19

open Polynomial IsLocalRing
namespace MF01.JetRadix.Tri.Even
open Hermite19.Jets Cubic

variable {R T : Type*} [CommRing R] [CommRing T] (z a b v u w : R)

lemma joint_map (f : R →+* T) (x : Select) :
    (joint z a b v u w x).map f=joint (f z) (f a) (f b) (f v) (f u) (f w) x := by
  simp only [joint,outer,inner,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    total_map,map_C,map_zero,map_pow]

lemma joint_bounds (hu : u*(az.d:R)=1) (hw : w*(qb.d:R)=1)
    (x : Select) (n i : ℕ)
    (h1 : System.norm 5 n i (x az) az.d) (h2 : System.norm 1 n i (x qb) qb.d) :
    (joint z a b v u w x).natDegree≤n ∧ (joint z a b v u w x).coeff i=1 := by
  obtain ⟨d1,c1⟩ := out_norm z a 0 v hu h1
  obtain ⟨d2,c2⟩ := out_norm (z^19) b 0 v hw h2
  obtain ⟨d3,c3⟩ := out_norm 0 0 0 v hu h1
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le d1 d2) d3),?_⟩
  unfold joint outer inner
  rw [coeff_sub,coeff_add,c1,c2,c3,add_sub_cancel_right]

lemma joint_origin (hw : w*(qb.d:R)=1) {r : R} (hr : 140*r=4*v^2-28*v-77) :
    joint 0 0 0 v u w System.m=1+X^2+C r*X^4 := by
  have he : qb.m.c.getD 0 []=[(⟨4,0,0,0⟩,-107123464448000),(⟨2,0,0,0⟩,qb.d),
      (⟨0,0,0,0⟩,qb.d)] ∧ qb.m.x.getD 0 []=[(⟨4,0,0,0⟩,-38953987072000)] ∧
      qb.m.y.getD 0 []=[(⟨4,0,0,0⟩,5564855296000)] := by decide +kernel
  have hp := congrArg (C (R:=R)) hw
  have hq := congrArg (C (R:=R)) hr
  rw [map_mul,map_one] at hp
  simp only [map_mul,map_sub,map_pow,map_ofNat] at hq
  obtain ⟨hc,hx,hy⟩ := qb_support.2.1
  rw [joint,add_sub_cancel_left,inner,zero_pow (by decide)]
  simp only [total,value,lift,origin hc,origin hx,origin hy,JetRadix.apply,he.1,he.2.1,he.2.2,
    JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial,pow_zero,mul_one,one_mul,add_zero]
  have hd : qb.d=194769935360000 := rfl
  simp only [hd,Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat] at hp ⊢
  linear_combination (1+X^2+C r*X^4)*hp-(1391213824000*C w*X^4)*hq

variable [IsLocalRing R] [PreValuationRing R] [NoZeroDivisors R] [CharP (ResidueField R) 19]
local notation "π" => residue R

theorem joint_vanish (f : R →+* T) (hf : ∀ c ∈ RingHom.ker f, π c=0)
    (h2 : IsUnit (2:R)) (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hv : relation v) (hu : u*(az.d:R)=1) (hw : w*(qb.d:R)=1)
    {r : ResidueField R} (hr : equation r=0) (heq : 140*r=4*(π v)^2-28*π v-77)
    {t : T} (ht : Fits (f z) (f a) (f b) t)
    {m s q l : R[X]} (hm : m.natDegree≤4) (hm0 : m.coeff 0=1) (hm2 : m.coeff 2=1)
    (hρ : m.map π=1+X^2+C r*X^4)
    (he : Rows 1 (original z a b m) s q l 0 0 0) :
    (joint (f z) (f a) (f b) (f v) (f u) (f w) System.r19).coeff 0=0 ∧
    (joint (f z) (f a) (f b) (f v) (f u) (f w) System.r21).coeff 0=0 ∧
    (joint (f z) (f a) (f b) (f v) (f u) (f w) System.r25).coeff 0=0 := by
  have hu' : f u*(az.d:T)=1 := by rw [← map_intCast f,← map_mul,hu,map_one]
  have hw' : f w*(qb.d:T)=1 := by rw [← map_intCast f,← map_mul,hw,map_one]
  have hW : π w*(qb.d:ResidueField R)=1 := by rw [← map_intCast π,← map_mul,hw,map_one]
  have ho : (joint z a b v u w System.m).map π=1+X^2+C r*X^4 := by
    rw [joint_map,hz,ha,hb,joint_origin _ _ _ hW heq]
  obtain ⟨_,_,_,_,_,_,_,hs,hb'⟩ := az_support
  obtain ⟨_,_,_,_,_,_,_,gs,gb⟩ := qb_support
  obtain ⟨dm,m0⟩ := joint_bounds z a b v u w hu hw System.m 4 0 az_fixed.1 qb_fixed.1
  have hj := (joint_bounds z a b v u w hu hw System.m 4 2 az_fixed.2 qb_fixed.2).2
  obtain ⟨ds,s0⟩ := joint_bounds z a b v u w hu hw System.s 16 0 hs gs
  obtain ⟨dq,q0⟩ := joint_bounds z a b v u w hu hw System.b 8 0 hb' gb
  have hh := joint_rows _ _ _ _ _ _ (relation_map _ f hv) hu' hw' ht
  rw [← joint_map z a b v u w f System.m,← joint_map z a b v u w f System.s,
    ← joint_map z a b v u w f System.b] at hh
  exact symmetric_transfer f hf h2 hz ha hb (by decide : 17≤19) (by decide)
    (regular_symmetric hr) hm hm0 hm2 hρ he dm ds dq m0 hj s0 q0 ho hh

end MF01.JetRadix.Tri.Even
