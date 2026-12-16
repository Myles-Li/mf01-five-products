import NLA.MF01.OuterFirst
import NLA.MF01.OuterSecond
import NLA.MF01.OuterResultant
import NLA.MF01.OuterProjection

/-! Both interpolation conditions and all last-step projections
hold for one and the same lift of the outside position. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {V : ValuationSubring AlgClosureReal}
variable {R : Type*} [CommRing R] [Nontrivial R] {φ : V →+* R}
variable {a w r u : V} {c : IntegralUnit V 12 14} {A N Z : V[X]} {t : ResidueField V}
local notation "π" => residue V

lemma quotient_linear {e : R} (hz : Z.map π=X+C t)
    (hb : c.B.map φ=X^3*r4 e*Z.map φ) :
    π (Z.coeff 0)=t ∧ Z.map φ=X+C (φ (Z.coeff 0)) := by
  have h := (c.prog.map φ).toSix
  have hm := monic_of_natDegree_le_of_coeff_eq_one 8 h.degB h.topB
  have hn := natDegree_eq_of_le_of_coeff_ne_zero h.degB (h.topB.trans_ne one_ne_zero)
  rw [hb] at hm hn
  obtain ⟨h4,hn4⟩ := mono4 e
  have h3 := (monic_X.pow 3).mul h4
  have hZ := h3.of_mul_monic_left hm
  rw [h3.natDegree_mul hZ,(monic_X.pow 3).natDegree_mul h4,natDegree_X_pow,hn4] at hn
  constructor
  · rw [← coeff_map,hz];simp
  rw [← coeff_map]
  exact hZ.eq_X_add_C (by omega)

variable [CharP (ResidueField V) 13]

theorem no_window [CharP R 13] (h : Quarter.Layer c a w r u A N) (hw : Window φ a w)
    (ht : t≠0) (ht' : 1+t≠0) (hp : locusValue t=0)
    (hs : c.reduce.S=Quarter.oct t^2) : False := by
  obtain ⟨D,K,f,g,hS,h8⟩ := first_lift h hw ht ht' hs
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨s,ha⟩ := (h2.dvd : (2:V)∣a)
  have hs0 : s≠0 := fun hs => h.live (by rw [ha,hs,mul_zero])
  have hs1 := h.small
  rw [ha,map_mul,map_ofNat] at hs1
  have hb := Quarter.octic c.reduce.prog.toSix hs
  obtain ⟨J,Z,hJ,hz,hB,hD,h4⟩ := second_lift hw ha hs0
    ((mul_eq_zero.mp hs1).resolve_left two_unit13) ht ht' hb hS
  rw [minor,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hw.little ha] at hB
  obtain ⟨hz0,hZ⟩ := quotient_linear hz hB
  rw [hZ] at hB h4
  rw [hD,hZ,← pow_mul] at h8
  have hd := pow_ne_zero 13 h.live
  have he := pow_ne_zero 5 hs0
  have hφ : φ (s^5)=0 := by rw [map_pow,disappears (hw.half ha).1 5 (by decide)]
  obtain ⟨L,E,hLE,hT,hP⟩ := last_pair φ c.prog.full hd he hφ hJ h.gap (inverse (φ w)) 10
  have hg := c.prog.degG
  have hj := c.prog.degJ
  rw [h.gap,natDegree_C_mul hd] at hg
  rw [hJ,natDegree_C_mul he] at hj
  have hx : System (φ (Z.coeff 0)) (φ a) (10*φ u) f g (c.B.map φ)
      (C (inverse (φ w))*J.map φ) (C 10*A.map φ) L E :=
    ⟨hw.third,hw.second,hw.locus (by rw [hz0,hp]),hB,
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hj),
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hg),h4,h8,hLE,hT,hP⟩
  exact hx.impossible

theorem exclude (h : Quarter.Layer c a w r u A N) (ht : t≠0) (ht' : 1+t≠0)
    (hp : locusValue t=0) (hs : c.reduce.S=Quarter.oct t^2) : False := by
  obtain ⟨hw,hn,hc⟩ := window h
  let _ := hn
  let _ := hc
  exact no_window h hw ht ht' hp hs

end MF01.LastGate.ContactLift.Outer
