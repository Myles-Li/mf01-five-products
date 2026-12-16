import NLA.MF01.TwinsFactors

/-! Include the boundary where both measured coefficients vanish.
Here the entire right octic must equal X^8. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {H j a b : F}

lemma Factors.quiet (h : Factors a b H j) (hH : H=0) (hj : j=0) :
    a=0 ∧ b=0 := by
  have h8 : (8:F)≠0 := by
    exact_mod_cast (show ((8:ℕ):F)≠0 from fun hz => (by decide : ¬13∣8)
      ((CharP.cast_eq_zero_iff _ 13 8).mp hz))
  have h10 : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun hz => (by decide : ¬13∣10)
      ((CharP.cast_eq_zero_iff _ 13 10).mp hz))
  rw [h.high] at hH
  rw [h.low] at hj
  have ha : a=0 := by
    by_contra ha
    have he : a^10=0 := by
      rcases mul_eq_zero.mp hj with h0|h0
      · have hb := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero h8 ha))
        rw [hb] at hH
        linear_combination hH-11963*a^10*(Outer.thirteen (R:=F))
      have hb : b= -4*a^2 := by linear_combination h0
      rw [hb] at hH
      linear_combination 2*hH+197*a^10*(Outer.thirteen (R:=F))
    exact pow_ne_zero 10 ha he
  refine ⟨ha,?_⟩
  by_contra hb
  rw [ha] at hH
  apply mul_ne_zero h10 (pow_ne_zero 5 hb)
  linear_combination hH

omit [CharP F 13] in
lemma Read.one {k : ℕ} (h : Side k P U H j) (hr : Read P U 1 H j) : P=X^8 := by
  have hx : X^10∣reflect 8 P-1 := by simpa only [one_pow] using hr.octic
  ext i
  by_cases hi : i≤8
  · have he := coeff_dvd_sub hx (by omega : 8-i<10)
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hi] at he
    rw [he,coeff_one,coeff_X_pow]
    split <;> split <;> first | rfl | omega
  rw [coeff_eq_zero_of_natDegree_lt (h.degP.trans_lt (lt_of_not_ge hi)),
    coeff_X_pow,if_neg (by omega)]

theorem Side.quiet (h : Side 14 P U H j) (hH : H=0) (hj : j=0) : P=X^8 := by
  obtain ⟨a,b,hr⟩ := h.right
  obtain ⟨ha,hb⟩ := hr.factors.quiet hH hj
  rw [ha,hb] at hr
  apply Read.one h
  simpa [two] using hr

theorem Side.separate (h : Side 14 P U H j) : H*j=0 := by
  obtain ⟨a,b,hr⟩ := h.right
  exact hr.factors.separate

end MF01.LastGate.ContactLift.Ends.Twins
