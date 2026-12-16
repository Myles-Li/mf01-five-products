import NLA.MF01.DepressedZeroLow

/-! Verified weighted coefficients of the formal square root. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero.Initial
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {b c s : F}
  (z : Initial Y b c s)
include z

lemma y12 : Y.coeff 12=b^6*(-3*s+4*s^2+s^3) := by
  have he := Series.recurrence z.start 11
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 12 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^3*(-72*s+78*s^2)*z.balance+
    b^6*(-6*s-12*s^2+46*s^3-24*s^4)*(zero13 (F:=F))

lemma y13 : Y.coeff 13=b^5*c*(-5*s+5*s^2+6*s^3+3*s^4) := by
  have he := Series.recurrence z.start 12
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 13 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^5*c*(10*s+8*s^2-12*s^3-2*s^4)*(zero13 (F:=F))

lemma y14 : Y.coeff 14=b^7*(-6*s^2+6*s^3-s^4+5*s^5) := by
  have he := Series.recurrence z.start 13
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 14 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^4*(-60*s+9*s^2+24*s^3)*z.balance+
    b^7*(-12*s-6*s^2+24*s^3-2*s^4-10*s^5)*(zero13 (F:=F))

lemma y15 : Y.coeff 15=b^6*c*(4*s+4*s^2+3*s^3-s^4-2*s^5) := by
  have he := Series.recurrence z.start 14
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 15 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^6*c*(-8*s+8*s^2+12*s^3+2*s^4)*(zero13 (F:=F))

lemma y16 : Y.coeff 16=b^8*(-5*s-6*s^2-s^3+5*s^4+s^6) := by
  have he := Series.recurrence z.start 15
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 16 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^5*(60*s-106*s^2-34*s^3-34*s^4)*z.balance+
    b^8*(10*s-9*s^2-46*s^3+18*s^4+4*s^5+10*s^6)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Zero.Initial
