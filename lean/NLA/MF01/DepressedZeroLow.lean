import NLA.MF01.DepressedZeroSeries

/-! Verified weighted coefficients of the formal square root. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero.Initial
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {b c s : F}
  (z : Initial Y b c s)
include z

lemma y2 : Y.coeff 2=b*(-6) := by
  have he := Series.recurrence z.start 1
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s2,z.next] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b*(1)*(zero13 (F:=F))

lemma y3 : Y.coeff 3=c*(-6) := by
  have he := Series.recurrence z.start 2
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s3,z.next] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    c*(1)*(zero13 (F:=F))

lemma y4 : Y.coeff 4=b^2*(-6*s) := by
  have he := Series.recurrence z.start 3
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s4,z.next,y2 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^2*(-3+s)*(zero13 (F:=F))

lemma y5 : Y.coeff 5=b*c*(-s) := by
  have he := Series.recurrence z.start 4
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s5,z.next,y2 z,y3 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b*c*(-6)*(zero13 (F:=F))

lemma y6 : Y.coeff 6=b^3*(4*s) := by
  have he := Series.recurrence z.start 5
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s6,z.next,y2 z,y3 z,y4 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    (36)*z.balance+
    b^3*(6+5*s-11*s^2)*(zero13 (F:=F))

lemma y7 : Y.coeff 7=b^2*c*(-3*s) := by
  have he := Series.recurrence z.start 6
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 7 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^2*c*(-6*s)*(zero13 (F:=F))

lemma y8 : Y.coeff 8=b^4*(-3*s+6*s^2+2*s^3) := by
  have he := Series.recurrence z.start 7
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 8 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b*(12*s)*z.balance+
    b^4*(6*s-4*s^3)*(zero13 (F:=F))

lemma y9 : Y.coeff 9=b^3*c*(6*s-6*s^2) := by
  have he := Series.recurrence z.start 8
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 9 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he

lemma y10 : Y.coeff 10=b^5*(5*s+3*s^2-6*s^3-2*s^4) := by
  have he := Series.recurrence z.start 9
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 10 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^2*(36*s+s^2)*z.balance+
    b^5*(2*s+20*s^2-8*s^3)*(zero13 (F:=F))

lemma y11 : Y.coeff 11=b^4*c*(5*s-s^2-s^3) := by
  have he := Series.recurrence z.start 10
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 11 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^4*c*(2*s-2*s^2+2*s^3)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Zero.Initial
