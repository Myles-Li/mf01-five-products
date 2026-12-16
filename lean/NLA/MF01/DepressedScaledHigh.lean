import NLA.MF01.DepressedScaledLow

/-! One recurrence on the two lines k=2 and k= -6. -/
open Polynomial
namespace MF01.LastGate.Depressed.Scaled.Branch
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {d k : F}
  (z : Branch Y d k)
include z

lemma y13 : Y.coeff 13=d^4+6*k*d^4+4*k*d^5 := by
  have he := Series.recurrence z.start 12
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 13 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (72*d^4)*z.line+
    (-12*d^4-24*k*d^4+4*k*d^5)*(zero13 (F:=F))

lemma y14 : Y.coeff 14= -2*d^5+4*k*d^4+k*d^5 := by
  have he := Series.recurrence z.start 13
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 14 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (3*d^4+12*d^5)*z.line+
    (9*d^4+4*d^5+4*k*d^4+4*k*d^5)*(zero13 (F:=F))

lemma y15 : Y.coeff 15= -3*d^5+6*d^6-3*k*d^4+3*k*d^5 := by
  have he := Series.recurrence z.start 14
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 15 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (72*d^5)*z.line+
    (4*d^5-18*k*d^5)*(zero13 (F:=F))

lemma y16 : Y.coeff 16= -4*d^4+3*d^5+5*k*d^5+3*k*d^6 := by
  have he := Series.recurrence z.start 15
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 16 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,y13 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (90*d^5+12*d^6)*z.line+
    (-5*d^4-12*d^5-6*d^6-32*k*d^5-4*k*d^6)*(zero13 (F:=F))

lemma y17 : Y.coeff 17=5*d^5-6*d^6+2*k*d^5+3*k*d^6 := by
  have he := Series.recurrence z.start 16
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 17 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,y13 z,
    y14 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (12*d^5-24*d^6)*z.line+
    (-6*d^5-4*k*d^5)*(zero13 (F:=F))

lemma y18 : Y.coeff 18=5*d^5-5*k*d^5+k*d^6-2*k*d^7 := by
  have he := Series.recurrence z.start 17
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 18 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,y13 z,
    y14 z,y15 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-42*d^5+93*d^6)*z.line+
    (10*d^5-7*d^6+22*k*d^5-32*k*d^6+12*k*d^7)*(zero13 (F:=F))

lemma y19 : Y.coeff 19=2*d^6-6*d^7+k*d^5-3*k*d^6-5*k*d^7 := by
  have he := Series.recurrence z.start 18
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 19 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,y13 z,
    y14 z,y15 z,y16 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (90*d^6+48*d^7)*z.line+
    (-4*d^6+8*d^7-4*k*d^5-18*k*d^6-12*k*d^7)*(zero13 (F:=F))

lemma y20 : Y.coeff 20= -5*d^5-6*d^6-4*d^7+d^8+3*k*d^6+6*k*d^7 := by
  have he := Series.recurrence z.start 19
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 20 (by decide) (by decide),z.y1,z.y2,y3 z,y4 z,y5 z,y6 z,
    y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,y13 z,
    y14 z,y15 z,y16 z,y17 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    (-42*d^6+54*d^7)*z.line+
    (-6*d^5+5*d^6-4*d^7-2*d^8+12*k*d^6-24*k*d^7)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Scaled.Branch
