import NLA.MF01.TwinsFlat

/-! When the reversed quartic really has degree four and the
twelfth coefficient vanishes it is the square of a quadratic. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {a b c d : F}

lemma Flat.square (h : Flat a b c d) (hd : d≠0)
    (ht : (four a b c d^7).coeff 12=0) :
    ∃ u v, four a b c d=(two u v)^2 := by
  let D := four a b c d
  let T := D^7
  let U := two (T.coeff 1) (T.coeff 2)
  have hc : D.coeff 0=1 := by simp [D,four,two,coeff_one]
  have hh : T.coeff 0=1 := by
    rw [show T=D^7 from rfl,coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,hc,one_pow]
  have hdU : U.natDegree≤2 := by unfold U two;compute_degree
  have hu : X^5∣T-U := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases hi' : 2 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hdU.trans_lt hi')]
      exact h.middle hd ht i hi' (by omega)
    interval_cases i <;> norm_num [U,two,coeff_one,coeff_C_mul_X_pow,coeff_C_mul_X,hh]
  have hg : X^5∣T^2-D := by
    have he := (pow_dvd_pow X (by decide : 5≤13)).trans (unit_thirteen hc)
    convert dvd_mul_of_dvd_left he D using 1
    unfold T;ring
  refine ⟨T.coeff 1,T.coeff 2,?_⟩
  change D=U^2
  apply Outer.agree (monic_X.pow 5)
    (show 4<(X^5:F[X]).natDegree by rw [natDegree_X_pow];decide)
    (by unfold D four two;compute_degree) (by rw [sq];exact natDegree_mul_le_of_le hdU hdU)
  convert dvd_sub (dvd_mul_of_dvd_left hu (T+U)) hg using 1;ring

lemma two_fifth (a b : F) :
    ((two a b)^7).coeff 5=a*(b-6*a^2)*(b+3*a^2) := by
  rw [two,quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (3*a^5+11*a^3*b+8*a*b^2)*(Outer.thirteen (R:=F))

lemma square_value (a b : F) :
    -2*(((two a b)^2)^10).coeff 5 = -2*a*(b-6*a^2)*(b+3*a^2) := by
  have hc : (two a b).coeff 0=1 := by simp [two,coeff_one]
  have hd : X^13∣((two a b)^2)^10-(two a b)^7 := by
    rw [← pow_mul,show 2*10=(13+7:ℕ) by decide,pow_add,← sub_one_mul]
    exact dvd_mul_of_dvd_left (unit_thirteen hc) _
  rw [coeff_dvd_sub hd (by decide : 5<13),two_fifth]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
