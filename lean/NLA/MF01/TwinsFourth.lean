import NLA.MF01.TwinsFlat

/-! In the late upper branch the fourth coefficient is exactly
the twelfth error, and is always zero on the right. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {a b c d : F} {P U : F[X]} {j : F} {k : ℕ}

lemma Flat.fourth (h : Flat a b c d) (hs : Side k P U 0 j)
    (hr : Read P U (four a b c d) 0 j) :
    (P^2).coeff 4= -2*(four a b c d^7).coeff 12 := by
  let D := four a b c d
  let R := reflect 8 P
  have hd : D.coeff 0=1 := by simp [D,four,two,coeff_one]
  have ht : (D^7).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hd,one_pow]
  have hp : R.coeff 0=1 := by
    rw [show R=reflect 8 P from rfl,coeff_reflect,revAt_le (by decide : 0≤8)]
    exact hs.topP
  have hn : R.natDegree≤8 := natDegree_reflect_le.trans (max_le le_rfl hs.degP)
  have he : X^12∣R-D^7 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases h0 : i<10
    · exact X_pow_dvd_iff.mp hr.octic _ h0
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by omega : 8 < i))]
    interval_cases i
    · rw [show (D^7).coeff 10=0 from h.tenth,sub_zero]
    rw [show (D^7).coeff 11=0 from h.eleventh,sub_zero]
  have hh : X^(12+1)∣(D^7)^2-D := by
    convert dvd_mul_of_dvd_left (unit_thirteen hd) D using 1
    ring
  have hx : X^12∣R^2-D := by
    convert dvd_add (dvd_mul_of_dvd_left he (R+D^7))
      ((pow_dvd_pow X (by decide : 12≤12+1)).trans hh) using 1;ring
  have hv := (first_error hp ht (hn.trans_lt (by decide)) hx hh).2
  have hh' : D.natDegree≤4 := by unfold D four two;compute_degree
  unfold R at hv
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hh'.trans_lt (by decide : 4<12)),
    sub_zero,sq,← reflect_mul _ _ hs.degP hs.degP,← sq,coeff_reflect,
    revAt_le (by decide : 12≤8+8)] at hv
  exact hv

theorem Side.right_fourth (h : Side 14 P U 0 j) : (P^2).coeff 4=0 := by
  obtain ⟨a,b,hr⟩ := h.right
  have hD : four a b 0 0=two a b := by simp [four]
  have hr' : Read P U (four a b 0 0) 0 j := by rw [hD];exact hr
  have he : (four a b 0 0^7).coeff 11+4*a*0=0 := by
    have hh := eleven_two a b
    rw [← hr.high,hr.ninth,mul_zero] at hh
    simpa [hD] using hh
  have hf := hr'.flat he
  rw [hf.fourth h hr',hf.twelfth,mul_zero,zero_mul,mul_zero]

end MF01.LastGate.ContactLift.Ends.Twins
