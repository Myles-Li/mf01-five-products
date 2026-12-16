import NLA.MF01.TwinsBalance

/-! A 5-term recurrence kills the quartic trace in the nonzero
twelfth case and the middle band in the zero case. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {a b c d : F}

lemma euler_coeff (P : F[X]) (n : ℕ) : (derivative P*X).coeff n=n*P.coeff n := by
  cases n with
  | zero => rw [coeff_mul_X_zero,Nat.cast_zero,zero_mul]
  | succ n => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

lemma times_four (P : F[X]) (a b c d : F) (i : ℕ) :
    (P*four a b c d).coeff (i+4)=P.coeff (i+4)+a*P.coeff (i+3)+b*P.coeff (i+2)+
      c*P.coeff (i+1)+d*P.coeff i := by
  rw [four,two,mul_add,mul_add,mul_add,mul_add,mul_one,
    ← mul_assoc P (C a),← mul_assoc P (C b),← mul_assoc P (C c),← mul_assoc P (C d)]
  simp only [coeff_add,coeff_mul_X,coeff_mul_X_pow _ 2 (i+2),coeff_mul_X_pow _ 3 (i+1),
    coeff_mul_X_pow _ 4 i,coeff_mul_C]
  ring

lemma recurrence (a b c d : F) (i : ℕ) :
    let T := (four a b c d)^7
    ((i:F)+4)*T.coeff (i+4)+((i:F)-4)*a*T.coeff (i+3)+((i:F)-12)*b*T.coeff (i+2)+
      ((i:F)-20)*c*T.coeff (i+1)+((i:F)-28)*d*T.coeff i=0 := by
  let D := four a b c d
  let T := D^7
  have he : (derivative T*X)*D=C 7*(T*(four a (2*b) (3*c) (4*d)-1)) := by
    have hh : derivative D*X=four a (2*b) (3*c) (4*d)-1 := by
      simp only [D,four,two,map_add,derivative_mul,derivative_one,derivative_C,
        derivative_X,derivative_pow,map_mul,map_ofNat,Nat.cast_ofNat,Nat.reduceSub]
      ring
    rw [← hh]
    unfold T
    rw [derivative_pow,Nat.cast_ofNat,map_ofNat];ring
  have h := congrArg (fun p : F[X] => p.coeff (i+4)) he
  change ((derivative T*X)*four a b c d).coeff _=_ at h
  rw [times_four,coeff_C_mul,mul_sub,mul_one,coeff_sub,times_four] at h
  simp only [euler_coeff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
  change ((i:F)+4)*T.coeff (i+4)+((i:F)-4)*a*T.coeff (i+3)+((i:F)-12)*b*T.coeff (i+2)+
      ((i:F)-20)*c*T.coeff (i+1)+((i:F)-28)*d*T.coeff i=0
  linear_combination h

end MF01.LastGate.ContactLift.Ends.Twins
