import NLA.MF01.TwinsFlat

/-! Short convolution proof of the four required coefficients.
The same partial square root supplies every row. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13]

set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
lemma central (b c d : F) :
    let D := four 0 b c d
    let T := D^7
    T.coeff 8= -4*b^4+b^2*d+b*c^2-5*d^2 ∧
    T.coeff 9=c*(-3*b^3+2*b*d-4*c^2) ∧
    T.coeff 10= -5*b^5-3*b^3*d+2*b^2*c^2+b*d^2+c^2*d ∧
    T.coeff 11=c*(b^4+4*b^2*d-3*b*c^2+d^2) ∧ (D^10).coeff 5= -b*c := by
  let D := four 0 b c d
  let T := D^7
  have hD : D.coeff 0=1 := by simp [D,four,two,coeff_one]
  have h0 : T.coeff 0=1 := by
    rw [show T=D^7 from rfl,coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,hD,one_pow]
  have hsq : X^13∣T^2-D := by
    convert dvd_mul_of_dvd_left (unit_thirteen hD) D using 1
    unfold T;ring
  have he (i : ℕ) (hi : i<13) := coeff_dvd_sub hsq hi
  simp only [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => T.coeff j*T.coeff k)] at he
  have hp := Outer.thirteen (R:=F)
  have h1 : T.coeff 1= 0 := by
    have h := he 1 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h
  have h2 : T.coeff 2= -6*b := by
    have h := he 2 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(-b)*hp
  have h3 : T.coeff 3= -6*c := by
    have h := he 3 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(-c)*hp
  have h4 : T.coeff 4= -5*b^2-6*d := by
    have h := he 4 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(2*b^2-d)*hp
  have h5 : T.coeff 5= 3*b*c := by
    have h := he 5 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(6*b*c)*hp
  have h6 : T.coeff 6= -4*b^3+3*b*d-5*c^2 := by
    have h := he 6 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(4*b^3+6*b*d+2*c^2)*hp
  have h7 : T.coeff 7= b^2*c+3*c*d := by
    have h := he 7 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5,h6] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(2*b^2*c+6*c*d)*hp
  have h8 : T.coeff 8= -4*b^4+b^2*d+b*c^2-5*d^2 := by
    have h := he 8 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5,h6,h7] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(5*b^4+2*b^2*d+2*b*c^2+2*d^2)*hp
  have h9 : T.coeff 9= c*(-3*b^3+2*b*d-4*c^2) := by
    have h := he 9 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5,h6,h7,h8] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(-8*b*c*d+4*c^3)*hp
  have h10 : T.coeff 10= -5*b^5-3*b^3*d+2*b^2*c^2+b*d^2+c^2*d := by
    have h := he 10 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5,h6,h7,h8,h9] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(6*b^5+3*b^2*c^2+2*b*d^2+2*c^2*d)*hp
  have h11 : T.coeff 11= c*(b^4+4*b^2*d-3*b*c^2+d^2) := by
    have h := he 11 (by decide)
    norm_num [Finset.sum_range_succ,D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,
      h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10] at h
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h-(4*b^4*c-4*b^2*c*d+2*c*d^2)*hp
  refine ⟨h8,h9,h10,h11,?_⟩
  change (D^10).coeff 5= -b*c
  rw [show D^10=T*(D*(D*D)) by unfold T;ring]
  have mul (A B : F[X]) (i) : (A*B).coeff i=
      ∑ j ∈ Finset.range (i+1), A.coeff j*B.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => A.coeff j*B.coeff k)]
  simp only [mul,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h0,h1,h2,h3,h4,h5]
  norm_num [D,four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
  linear_combination -2*b*c*hp

lemma central9 (b c d : F) : (four 0 b c d^7).coeff 9=c*(-3*b^3+2*b*d-4*c^2) :=
  (central b c d).2.1

lemma central11 (b c d : F) : (four 0 b c d^7).coeff 11=c*(b^4+4*b^2*d-3*b*c^2+d^2) :=
  (central b c d).2.2.2.1

lemma central10 (b d : F) : (four 0 b 0 d^7).coeff 10=b*(d-6*b^2)*(d+3*b^2) := by
  have he := (central b 0 d).2.2.1
  linear_combination he+b^5*(Outer.thirteen (R:=F))

lemma central5 (b c d : F) : (four 0 b c d^10).coeff 5= -b*c :=
  (central b c d).2.2.2.2

lemma central8 (b : F) : (four 0 b 0 (-3*b^2)^7).coeff 8=0 := by
  have he := (central b 0 (-3*b^2)).1
  linear_combination he-4*b^4*(Outer.thirteen (R:=F))

end MF01.LastGate.ContactLift.Ends.Twins
