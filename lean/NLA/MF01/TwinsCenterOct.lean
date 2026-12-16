import NLA.MF01.TwinsBaseInputs

/-! The high part of the reference octic squared, and its
uniqueness in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


set_option maxHeartbeats 500000 in
lemma baseP_high (a : R) :
    (baseP a^2).coeff 12=3*a^4 ∧ (baseP a^2).coeff 13=4*a^3 ∧
    (baseP a^2).coeff 14= -2*a^2 ∧ (baseP a^2).coeff 15=0 ∧
    (baseP a^2).coeff 16=1 := by
  simp only [sq,conv_n]
  norm_num [Finset.sum_range_succ,baseP,coeff_pack]
  repeat' constructor
  all_goals ring

variable {F : Type*} [Field F] [CharP F 13] {x j : F} {P U : F[X]}

lemma Read.center_oct (h : Read P U (four 0 (-2*x^2) (4*x^3) (3*x^4)) 0 j)
    (hs : Side 12 P U 0 j) : P=baseP x := by
  let D := four 0 (-2*x^2) (4*x^3) (3*x^4)
  have hd : D.coeff 0=1 := by simp [D,four,two,coeff_one]
  have hh : X^10∣(reflect 8 P)^2-D := by
    have hx : X^10∣reflect 8 P-D^7 := h.octic
    have ht : X^13∣(D^7)^2-D := by
      convert dvd_mul_of_dvd_left (unit_thirteen hd) D using 1;ring
    convert dvd_add (dvd_mul_of_dvd_left hx (reflect 8 P+D^7))
      ((pow_dvd_pow X (by decide : 10≤13)).trans ht) using 1;ring
  obtain ⟨hp,ht⟩ := baseP_bound x
  apply unique_part two_unit13 (monic_of_natDegree_le_of_coeff_eq_one 8 hs.degP hs.topP)
    (natDegree_eq_of_le_of_coeff_ne_zero hs.degP (hs.topP.trans_ne one_ne_zero))
    (monic_of_natDegree_le_of_coeff_eq_one 8 hp ht)
    (natDegree_eq_of_le_of_coeff_ne_zero hp (ht.trans_ne one_ne_zero))
  have he (i : ℕ) (hi : i<10) := coeff_dvd_sub hh hi
  simp only [sq,← reflect_mul P P hs.degP hs.degP,coeff_reflect] at he
  have hev (i : ℕ) (hi : i<10) : (P^2).coeff (16-i)=D.coeff i := by
    have hr := he i hi
    rw [revAt_le (by omega : i≤8+8)] at hr
    rw [sq];exact hr
  obtain ⟨_,_,_,_,h8,h9,h10,h11⟩ := baseP_rows x
  obtain ⟨h12,h13,h14,h15,h16⟩ := baseP_high x
  have hl : (P^2-baseP x^2).natDegree≤7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases ha : i<12
    · rw [hs.vanish i (by omega) ha]
      interval_cases i <;> simp [h8,h9,h10,h11,Outer.thirteen (R:=F)]
    by_cases hb : 16 < i
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];have := hs.degP;omega : (P^2).natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];omega : (baseP x^2).natDegree < i)]
    rw [← show 16-(16-i)=i by omega,hev _ (by omega)]
    interval_cases i <;> simp only [D,four,two,Nat.reduceSub,h12,h13,h14,h15,h16,
      coeff_add,coeff_C_mul_X_pow] <;> norm_num [coeff_one]
  exact hl.trans_lt (by decide)

end MF01.LastGate.ContactLift.Ends.Twins
