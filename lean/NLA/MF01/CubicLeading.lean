import NLA.MF01.CubicExpansion

open Polynomial IsLocalRing
namespace MF01.Cubic19
open Hermite19 Truncated19

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

local notation "π" => residue V

omit [CharP (ResidueField V) 19] in
lemma unit_of_residue {x : V} (h : π x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hn))

variable {u v w s g d t0 t1 t2 t3 t4 t5 : V} {A S B L E : V[X]}

omit [CharP (ResidueField V) 19] in
lemma extra {n z p q r : V} (hn : IsUnit n)
    (h0 : b7 u v w=d*t0) (h1' : b8 u v w=d*t1) (h2' : b9 u v w=d*t2)
    (he : n*z=p*b7 u v w+q*b8 u v w+r*b9 u v w)
    (hp : π p=0) (hq : π q=0) (hr : π r=0) :
    ∃ t, z=d*t ∧ π t=0 := by
  obtain ⟨i,hi⟩ := hn.exists_left_inv
  refine ⟨i*(p*t0+q*t1+r*t2),?_,by simp [hp,hq,hr]⟩
  rw [h0,h1',h2'] at he
  calc
    _ = i*(n*z) := by rw [← mul_assoc,hi,one_mul]
    _ = _ := by rw [he];ring

lemma leading (hu : π u=0) (hv : π v=0) (hw : π w=0) (hs : π s=0)
    (hA : A.map π = X^19) (h : Six (specialP A u v w s g) S B L E)
    (hd : d ≠ 0) (hπ : π d=0)
    (h0 : b7 u v w=d*t0) (ha : b8 u v w=d*t1)
    (hb : b9 u v w=d*t2) (hc : g=d*t3) (he : 19*s^11=d*t4) (hf : s^19=d*t5) :
    ∃ z : ResidueField V, π t0=10*z ∧ π t1=4*z ∧ π t2=7*z ∧
      -(π t3)=2*z ∧ π t4*2^11*(-3536)=14*z ∧ z=π t5*2^19*(-55621280) := by
  have n5 : IsUnit (5:V) := by
    apply unit_of_residue
    rw [map_ofNat]
    exact_mod_cast (cast19_ne (F:=ResidueField V) 5 (by decide))
  have n55 : IsUnit (55:V) := by
    apply unit_of_residue
    rw [map_ofNat]
    exact_mod_cast (cast19_ne (F:=ResidueField V) 55 (by decide))
  obtain ⟨t6,h6',k6⟩ := extra n5 h0 ha hb (combo10 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv]) (by simp [hu])
  obtain ⟨t7,h7,k7⟩ := extra n55 h0 ha hb (combo11 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv,hw]) (by simp [hu,hv])
  obtain ⟨t8,h8,k8⟩ := extra n55 h0 ha hb (combo12 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv,hw]) (by simp [hu,hv,hw])
  obtain ⟨hdeg,ht⟩ := approxS_top u v w s
  obtain ⟨e0,e1,e2,e3,e4⟩ := h.special_lift π (two_unit V) hdeg ht hd
    (err_eq h0 ha hb hc he hf h6' h7 h8) hπ (approxS_map π hu hv hw hs)
    (err_map π hu hv hw hs hA k6 k7 k8)
  exact ⟨_,e0,e1,e2,e3,e4,rfl⟩

structure Layer (u v w s g d t0 t1 t2 t3 t4 t5 : V) : Prop where
  nd : d ≠ 0
  sd : π d = 0
  p0 : b7 u v w = d*t0
  p1 : b8 u v w = d*t1
  p2 : b9 u v w = d*t2
  p3 : g = d*t3
  p4 : 19*s^11 = d*t4
  p5 : s^19 = d*t5
  unit2 : IsUnit t2
  unit5 : IsUnit t5
  ratio0 : 7*π t0 = 10*π t2
  ratio1 : 7*π t1 = 4*π t2

lemma get_layer (hu : π u=0) (hv : π v=0) (hw : π w=0) (hs : π s=0)
    (hg : π g=0) (hgn : g ≠ 0) (hA : A.map π = X^19)
    (h : Six (specialP A u v w s g) S B L E) :
    ∃ d t0 t1 t2 t3 t4 t5, Layer u v w s g d t0 t1 t2 t3 t4 t5 := by
  let xs := [b7 u v w,b8 u v w,b9 u v w,g,19*s^11,s^19]
  obtain ⟨d,hd,hdvd⟩ := choose_common xs (by simp [xs])
  obtain ⟨t0,k0⟩ := hdvd (b7 u v w) (by simp [xs])
  obtain ⟨t1,k1⟩ := hdvd (b8 u v w) (by simp [xs])
  obtain ⟨t2,k2⟩ := hdvd (b9 u v w) (by simp [xs])
  obtain ⟨t3,k3⟩ := hdvd g (by simp [xs])
  obtain ⟨t4,k4⟩ := hdvd (19*s^11) (by simp [xs])
  obtain ⟨t5,k5⟩ := hdvd (s^19) (by simp [xs])
  have hn : d ≠ 0 := by
    intro he
    exact hgn (k3.trans (by rw [he,zero_mul]))
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hd
  have hπ : π d = 0 := by
    rcases hd with he|he|he|he|he|he <;> simp [he,b7,b8,b9,hu,hv,hw,hs,hg]
  obtain ⟨z,e0,e1,e2,e3,e4,e5⟩ := leading hu hv hw hs hA h hn hπ k0 k1 k2 k3 k4 k5
  have hz : z ≠ 0 := by
    intro he
    have h2 : (2:ResidueField V) ≠ 0 := by
      exact_mod_cast (cast19_ne (F:=ResidueField V) 2 (by decide))
    have h3536 : (3536:ResidueField V) ≠ 0 := by
      exact_mod_cast (cast19_ne (F:=ResidueField V) 3536 (by decide))
    have h556 : (55621280:ResidueField V) ≠ 0 := by
      exact_mod_cast (cast19_ne (F:=ResidueField V) 55621280 (by decide))
    have bad (x : V) (hx : d=d*x) (hπx : π x = 0) : False := by
      have hu' := mul_left_cancel₀ hn ((mul_one d).trans hx)
      rw [← hu',map_one] at hπx
      exact one_ne_zero hπx
    simp only [he,mul_zero] at e0 e1 e2 e3 e4 e5
    have z4 := (mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right
      (neg_ne_zero.mpr h3536))).resolve_right (pow_ne_zero 11 h2)
    have z5 := (mul_eq_zero.mp ((mul_eq_zero.mp e5.symm).resolve_right
      (neg_ne_zero.mpr h556))).resolve_right (pow_ne_zero 19 h2)
    rcases hd with e|e|e|e|e|e
    · exact bad _ (e.trans k0) e0
    · exact bad _ (e.trans k1) e1
    · exact bad _ (e.trans k2) e2
    · exact bad _ (e.trans k3) (neg_eq_zero.mp e3)
    · exact bad _ (e.trans k4) z4
    · exact bad _ (e.trans k5) z5
  refine ⟨d,t0,t1,t2,t3,t4,t5,hn,hπ,k0,k1,k2,k3,k4,k5,?_,?_,?_,?_⟩
  · apply unit_of_residue
    rw [e2]
    have h7 : (7:ResidueField V) ≠ 0 := by
      exact_mod_cast (cast19_ne (F:=ResidueField V) 7 (by decide))
    exact mul_ne_zero h7 hz
  · apply unit_of_residue
    intro he
    rw [he,zero_mul,zero_mul] at e5
    exact hz e5
  · rw [e0,e2];ring
  · rw [e1,e2];ring

end MF01.Cubic19
