import NLA.MF01.DepressedScaledBranch

/-! One recurrence on the two lines k=2 and k= -6. -/
open Polynomial
namespace MF01.LastGate.Depressed.Scaled.Branch
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {d k : F}
  (z : Branch Y d k)
include z

lemma y3 : Y.coeff 3= -6*k*d := by
  have he := Series.recurrence z.start 2
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s3,z.y1,z.y2] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (k*d)*(zero13 (F:=F))

lemma y4 : Y.coeff 4= -6*d := by
  have he := Series.recurrence z.start 3
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s4,z.y1,z.y2] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (d)*(zero13 (F:=F))

lemma y5 : Y.coeff 5= -d^2 := by
  have he := Series.recurrence z.start 4
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s5,z.y1,z.y2] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he

lemma y6 : Y.coeff 6=6*d^2 := by
  have he := Series.recurrence z.start 5
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.s6,z.y1,z.y2,y3 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-36*d^2)*z.line+
    (2*d^2+11*k*d^2)*(zero13 (F:=F))

lemma y7 : Y.coeff 7=3*k*d^2 := by
  have he := Series.recurrence z.start 6
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 7 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-6*k*d^2)*(zero13 (F:=F))

lemma y8 : Y.coeff 8= -5*d^2-6*k*d^3 := by
  have he := Series.recurrence z.start 7
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 8 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-2*d^2)*(zero13 (F:=F))

lemma y9 : Y.coeff 9= -6*d^3-3*k*d^3 := by
  have he := Series.recurrence z.start 8
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 9 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (6*k*d^3)*(zero13 (F:=F))

lemma y10 : Y.coeff 10=5*d^3+6*d^4+6*k*d^3 := by
  have he := Series.recurrence z.start 9
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 10 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (36*d^3)*z.line+
    (2*d^3-d^4-12*k*d^3)*(zero13 (F:=F))

lemma y11 : Y.coeff 11=3*d^4+k*d^3+k*d^4 := by
  have he := Series.recurrence z.start 10
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 11 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-72*d^4)*z.line+
    (6*d^4-2*k*d^3+22*k*d^4)*(zero13 (F:=F))

lemma y12 : Y.coeff 12= -4*d^3+3*k*d^4 := by
  have he := Series.recurrence z.start 11
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 12 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-36*d^4)*z.line+
    (-4*d^3)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Scaled.Branch
