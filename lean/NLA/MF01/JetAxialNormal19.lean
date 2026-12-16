import NLA.MF01.JetAxialPair19
import NLA.MF01.JetSymmetricTransfer19

open Polynomial IsLocalRing
namespace MF01.JetRadix.Axial
open Hermite19.Jets

variable {R T : Type*} [CommRing R] [CommRing T] (z a b u v : R)

lemma joint_map (f : R →+* T) (x : Select) :
    (joint z a b u v x).map f=joint (f z) (f a) (f b) (f u) (f v) x := by
  simp only [joint,outer,inner,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    JetRadix.sum_map,map_C,map_zero,map_pow]

lemma joint_bounds (hu : u*(az.d:R)=1) (hv : v*(qb.d:R)=1)
    (x : Select) (n : ℕ)
    (h1 : azSystem.normal 9 n (x az)) (h2 : qbSystem.normal 3 n (x qb)) :
    (joint z a b u v x).natDegree≤n ∧ (joint z a b u v x).coeff 0=1 := by
  obtain ⟨d1,c1⟩ := out_normal z a 0 u (p:=azSystem) hu h1
  obtain ⟨d2,c2⟩ := out_normal (z^19) b 0 v (p:=qbSystem) hv h2
  obtain ⟨d3,c3⟩ := out_normal 0 0 0 u (p:=azSystem) hu h1
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le d1 d2) d3),?_⟩
  unfold joint outer inner
  rw [coeff_sub,coeff_add,c1,c2,c3,add_sub_cancel_right]

lemma joint_fourth (hu : u*(az.d:R)=1) (hv : v*(qb.d:R)=1) :
    (joint z a b u v Tables.m).coeff 4=1 := by
  have eq {d : ℕ} {x : Seq} (z a u : R) (h : coeffs 4 x=coeffs 0 x) :
      (sum z a 0 d x*C u).coeff 4=(sum z a 0 d x*C u).coeff 0 := by
    have he := congrArg (sum z a 0 d) h
    rw [sum_cut,sum_cut] at he
    rw [coeff_mul_C,coeff_mul_C,C_injective he]
  have hm := (joint_bounds z a b u v hu hv Tables.m 4 az_fixed.1 qb_fixed.1).2
  unfold joint outer inner at hm ⊢
  rw [coeff_sub,coeff_add] at hm ⊢
  rw [eq _ _ _ az_fixed.2,eq _ _ _ qb_fixed.2,eq _ _ _ az_fixed.2]
  exact hm

lemma joint_origin (hv : v*(qb.d:R)=1) : joint 0 0 0 u v Tables.m=1+X^4 := by
  have he : qb.m.getD 0 []=[(⟨4,0,0,0⟩,qb.d),(⟨0,0,0,0⟩,qb.d)] := by decide +kernel
  have hp := congrArg (C (R:=R)) hv
  rw [map_mul,map_one] at hp
  rw [joint,add_sub_cancel_left,inner,zero_pow (by decide),
    origin (show valid false 3 qb.m from qb_support.2.1),JetRadix.apply,he]
  simp only [JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial,
    pow_zero,mul_one,one_mul,add_zero]
  linear_combination (1+X^4)*hp

variable [IsLocalRing R] [PreValuationRing R] [NoZeroDivisors R] [CharP (ResidueField R) 19]
local notation "π" => residue R

theorem joint_vanish (f : R →+* T) (hf : ∀ c ∈ RingHom.ker f, π c=0)
    (h2 : IsUnit (2:R)) (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hu : u*(az.d:R)=1) (hv : v*(qb.d:R)=1)
    {t : T} (ht : Fits (f z) (f a) (f b) t)
    {m s q l : R[X]} (hm : m.natDegree≤4) (hm0 : m.coeff 0=1) (hm4 : m.coeff 4=1)
    (hρ : m.map π=1+X^4)
    (he : Rows 1 (original z a b m) s q l 0 0 0) :
    (joint (f z) (f a) (f b) (f u) (f v) Tables.r17).coeff 0=0 ∧
    (joint (f z) (f a) (f b) (f u) (f v) Tables.r21).coeff 0=0 ∧
    (joint (f z) (f a) (f b) (f u) (f v) Tables.r25).coeff 0=0 := by
  have hu' : f u*(az.d:T)=1 := by rw [← map_intCast f,← map_mul,hu,map_one]
  have hv' : f v*(qb.d:T)=1 := by rw [← map_intCast f,← map_mul,hv,map_one]
  have hV : π v*(qb.d:ResidueField R)=1 := by rw [← map_intCast π,← map_mul,hv,map_one]
  have ho : (joint z a b u v Tables.m).map π=1+X^4 := by
    rw [joint_map,hz,ha,hb,joint_origin _ _ hV]
  obtain ⟨_,_,_,_,_,_,_,hs,hb'⟩ := az_support
  obtain ⟨_,_,_,_,_,_,_,gs,gb⟩ := qb_support
  obtain ⟨dm,m0⟩ := joint_bounds z a b u v hu hv Tables.m 4 az_fixed.1 qb_fixed.1
  obtain ⟨ds,s0⟩ := joint_bounds z a b u v hu hv Tables.s 16 hs gs
  obtain ⟨dq,q0⟩ := joint_bounds z a b u v hu hv Tables.b 8 hb' gb
  have hr := joint_rows _ _ _ _ _ hu' hv' ht
  rw [← joint_map z a b u v f Tables.m,← joint_map z a b u v f Tables.s,
    ← joint_map z a b u v f Tables.b] at hr
  exact symmetric_transfer f hf h2 hz ha hb (by decide : 17≤17) (by decide)
    regular_axial hm hm0 hm4 hρ he dm ds dq m0 (joint_fourth z a b u v hu hv) s0 q0 ho hr

end MF01.JetRadix.Axial
