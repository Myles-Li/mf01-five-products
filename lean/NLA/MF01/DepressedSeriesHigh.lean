import NLA.MF01.DepressedSeriesLow

/-! Verified weighted coefficients of the formal square root. -/
open Polynomial
namespace MF01.LastGate.Depressed.Series.Initial
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {b c t : F}
  (z : Initial Y b c t)
include z

lemma y12 : Y.coeff 12=b^6*(2-6*t-t^2+4*t^3) := by
  have he := recurrence z.start 11
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 12 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^3*(10-42*t)*z.balance+
    b^6*(-8-10*t-4*t^2+4*t^3)*(zero13 (F:=F))

lemma y13 : Y.coeff 13=b^5*c*(-6+5*t-6*t^2) := by
  have he := recurrence z.start 12
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 13 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^5*c*(-8-2*t+2*t^2)*(zero13 (F:=F))

lemma y14 : Y.coeff 14=b^7*(-6+5*t-6*t^3) := by
  have he := recurrence z.start 13
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 14 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^4*(37+16*t-3*t^2)*z.balance+
    b^7*(-19*t+15*t^3)*(zero13 (F:=F))

lemma y15 : Y.coeff 15=b^6*c*(6-t^2+3*t^3) := by
  have he := recurrence z.start 14
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 15 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^6*c*(-2+2*t)*(zero13 (F:=F))

lemma y16 : Y.coeff 16=b^8*(3+3*t+3*t^3-4*t^4) := by
  have he := recurrence z.start 15
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 16 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^5*(42-68*t+76*t^2)*z.balance+
    b^8*(-10+16*t^2-6*t^3-5*t^4)*(zero13 (F:=F))

lemma y17 : Y.coeff 17=b^7*c*(-2*t+5*t^2+5*t^3) := by
  have he := recurrence z.start 16
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 17 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^7*c*(6+12*t+2*t^2-4*t^3)*(zero13 (F:=F))

lemma y18 : Y.coeff 18=b^9*(-4*t^2+5*t^3+5*t^4) := by
  have he := recurrence z.start 17
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 18 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z,y16 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^6*(-138+66*t-39*t^2-42*t^3)*z.balance+
    b^9*(8+14*t+15*t^3-4*t^4)*(zero13 (F:=F))

lemma y19 : Y.coeff 19=b^8*c*(5*t+6*t^2+t^3+t^4) := by
  have he := recurrence z.start 18
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 19 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z,y16 z,y17 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^8*c*(8-2*t-2*t^2+14*t^3-4*t^4)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Series.Initial
