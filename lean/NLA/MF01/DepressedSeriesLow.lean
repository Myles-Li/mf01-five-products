import NLA.MF01.DepressedSeries

/-! Verified weighted coefficients of the formal square root. -/
open Polynomial
namespace MF01.LastGate.Depressed.Series.Initial
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {b c t : F}
  (z : Initial Y b c t)
include z

lemma y2 : Y.coeff 2=b*(-6) := by
  have he := recurrence z.start 1
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s2,z.next] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b*(1)*(zero13 (F:=F))

lemma y3 : Y.coeff 3=c*(-6) := by
  have he := recurrence z.start 2
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s3,z.next] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    c*(1)*(zero13 (F:=F))

lemma y4 : Y.coeff 4=b^2*(6+6*t) := by
  have he := recurrence z.start 3
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s4,z.next,y2 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^2*(-4-t)*(zero13 (F:=F))

lemma y5 : Y.coeff 5=b*c*(5) := by
  have he := recurrence z.start 4
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s5,z.next,y2 z,y3 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b*c*(-6)*(zero13 (F:=F))

lemma y6 : Y.coeff 6=b^3*(4+6*t) := by
  have he := recurrence z.start 5
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s6,z.next,y2 z,y3 z,y4 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    (36)*z.balance+
    b^3*(5+2*t)*(zero13 (F:=F))

lemma y7 : Y.coeff 7=b^2*c*(1-3*t) := by
  have he := recurrence z.start 6
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 7 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^2*c*(10+6*t)*(zero13 (F:=F))

lemma y8 : Y.coeff 8=b^4*(6+4*t-5*t^2) := by
  have he := recurrence z.start 7
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 8 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b*(-60)*z.balance+
    b^4*(4*t-2*t^2)*(zero13 (F:=F))

lemma y9 : Y.coeff 9=b^3*c*(t) := by
  have he := recurrence z.start 8
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 9 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^3*c*(-2*t)*(zero13 (F:=F))

lemma y10 : Y.coeff 10=b^5*(-1+3*t-6*t^2) := by
  have he := recurrence z.start 9
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 10 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^2*(13+36*t)*z.balance+
    b^5*(2-7*t-12*t^2)*(zero13 (F:=F))

lemma y11 : Y.coeff 11=b^4*c*(-3-t+t^2) := by
  have he := recurrence z.start 10
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 11 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^4*c*(2+2*t-2*t^2)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Series.Initial
