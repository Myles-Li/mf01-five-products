import NLA.MF01.TwinsCenteredHigh

/-! The two high invariants cannot both agree on the genuine even
quartic. Their simplest difference is a product of three factors. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

lemma Read.even_full {d : F} (h : Read P U (four 0 b 0 d) H 0) :
    P.coeff 6=7*b ∧ P.coeff 4=21*b^2+7*d ∧
    P.coeff 2=35*b^3+42*b*d ∧ P.coeff 0=35*b^4+105*b^2*d+21*d^2 ∧
    U.coeff 2=10*b ∧ U.coeff 0=45*b^2+10*d ∧
    P.coeff 1=0 ∧ P.coeff 3=0 ∧ U.coeff 1=0 ∧ U.coeff 3=0 ∧ P.coeff 5=0 := by
  have hp (i : ℕ) (hi : i≤8) : P.coeff (8-i)=
      if 2∣i then (two b d^7).coeff (i/2) else 0 := by
    rw [← coeff_expand (by decide : 0<2),map_pow,← even_expand,
      ← coeff_dvd_sub h.octic (by omega : i<10),coeff_reflect,revAt_le hi]
  have hu (i : ℕ) (hi : i≤4) : U.coeff (4-i)=
      if 2∣i then (two b d^10).coeff (i/2) else 0 := by
    rw [← coeff_expand (by decide : 0<2),map_pow,← even_expand,
      ← coeff_dvd_sub h.quartic (by omega : i<5),coeff_reflect,revAt_le hi]
  rw [hp 2 (by decide),hp 4 (by decide),hp 6 (by decide),hp 8 (by decide),
    hu 2 (by decide),hu 4 (by decide),hp 7 (by decide),hp 5 (by decide),hu 3 (by decide),
    hu 1 (by decide),hp 3 (by decide)]
  norm_num [two,quad_coeff,Finset.sum_range_succ,Nat.choose]
  repeat' constructor
  all_goals ring

variable [CharP F 13] {d t : F}

lemma Read.even_high (h : Read P U (four 0 b 0 d) H 0)
    (hs : Side 12 P U H 0) (hh : H= -2*b*(d-6*b^2)*(d+3*b^2)) :
    (U^2-P).coeff 2=7*b^3+2*b*d ∧
    highEntry H P U=8*(7*b^3+2*b*d)^2-d^2*(d+b^2) ∧ rho P U=0 := by
  obtain ⟨_,p4,p2,p0,u2,u0,p1,p3,u1,u3,p5⟩ := h.even_full
  have hp := Outer.thirteen (R:=F)
  have hu := monic_of_natDegree_le_of_coeff_eq_one 4 hs.degU hs.topU
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hs.degU (hs.topU.trans_ne one_ne_zero)
  rw [low_two_entry,highEntry,rho_high hu hd (hs.vanish 7 le_rfl (by decide))]
  simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,zero_add,
    p0,p1,p2,p3,p4,p5,u0,u1,u2,u3,hh,zero_mul,mul_zero,add_zero,sub_zero]
  refine ⟨?_,?_,?_⟩
  · linear_combination (66*b^3+12*b*d)*hp
  · linear_combination (181*d^3+2549*d^2*b^2+4752*d*b^4+1296*b^6)*hp
  trivial

lemma even_not_both (hb : b≠0) (hd : d≠0)
    (hh : -2*b*(d-6*b^2)*(d+3*b^2)=10*t^5)
    (hB : 7*b^3+2*b*d=7*t^3)
    (hE : 8*(7*b^3+2*b*d)^2-d^2*(d+b^2)=2*t^6) : False := by
  have hp := Outer.thirteen (R:=F)
  rw [hB] at hE
  have he : d+b^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -hE+30*t^6*hp
  rw [eq_neg_of_add_eq_zero_left he] at hh hB
  have hs : (7*b^3+2*b*(-b^2))^5=2*(-2*b*(-b^2-6*b^2)*(-b^2+3*b^2))^3 := by
    rw [hB,hh]
    linear_combination 1139*t^15*hp
  apply mul_ne_zero two_unit13 (pow_ne_zero 15 hb)
  linear_combination hs+3137*b^15*hp

end MF01.LastGate.ContactLift.Ends.Twins
