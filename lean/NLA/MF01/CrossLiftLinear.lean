import NLA.MF01.CrossLiftNinth

/-! The linear branch of the ninth row. The skew projection of J
    minus its first coefficient times the skew projection of D²
    equals 5 a^13. All coefficients are obtained by a short recurrence. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {a b : F}

structure Linear (Y : F[X]) (a b : F) : Prop where
  start : Y.coeff 0=1
  degree : Y.natDegree≤8
  s1 : (Y^2).coeff 1=a
  s2 : (Y^2).coeff 2=b
  s3 : (Y^2).coeff 3= -2*a^3-4*a*b
  rest : ∀ i : ℕ, 3 < i → i ≤ 8 → (Y^2).coeff i=0

namespace Linear
variable (h : Linear Y a b)
include h

lemma y1 : Y.coeff 1 = -6*a := by
  have he := Depressed.Series.recurrence h.start 0
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.s1] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(a)*(zero13 (F:=F))

lemma y2 : Y.coeff 2 = -5*a^2-6*b := by
  have he := Depressed.Series.recurrence h.start 1
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.s2,y1 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(-2*a^2+b)*(zero13 (F:=F))

lemma y3 : Y.coeff 3 = -5*a^3+a*b := by
  have he := Depressed.Series.recurrence h.start 2
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.s3,y1 h,y2 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(-4*a^3-6*a*b)*(zero13 (F:=F))

lemma y4 : Y.coeff 4 = 3*a^4+2*a^2*b-5*b^2 := by
  have he := Depressed.Series.recurrence h.start 3
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.rest 4 (by decide) (by decide),y1 h,y2 h,y3 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(-7*a^4-4*a^2*b-2*b^2)*(zero13 (F:=F))

lemma y5 : Y.coeff 5 = 6*a^5+2*a*b^2 := by
  have he := Depressed.Series.recurrence h.start 4
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.rest 5 (by decide) (by decide),y1 h,y2 h,y3 h,y4 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(-2*a^5-2*a^3*b-4*a*b^2)*(zero13 (F:=F))

lemma y6 : Y.coeff 6 = 6*a^6-6*a^4*b+5*a^2*b^2-4*b^3 := by
  have he := Depressed.Series.recurrence h.start 5
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.rest 6 (by decide) (by decide),y1 h,y2 h,y3 h,y4 h,y5 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(5*a^6+6*a^4*b-a^2*b^2-4*b^3)*(zero13 (F:=F))

lemma y7 : Y.coeff 7 = 3*a^7-6*a^5*b+6*a*b^3 := by
  have he := Depressed.Series.recurrence h.start 6
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.rest 7 (by decide) (by decide),y1 h,y2 h,y3 h,y4 h,y5 h,y6 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(12*a^7+2*a^5*b+2*a^3*b^2-2*a*b^3)*(zero13 (F:=F))

lemma y8 : Y.coeff 8 = 2*a^8-3*a^6*b-a^4*b^2+2*a^2*b^3-4*b^4 := by
  have he := Depressed.Series.recurrence h.start 7
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [h.rest 8 (by decide) (by decide),y1 h,y2 h,y3 h,y4 h,y5 h,y6 h,y7 h] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+(11*a^8-6*a^6*b+2*a^4*b^2+8*a^2*b^3-5*b^4)*(zero13 (F:=F))

lemma skew :
    2*(Y^2).coeff 13-Y.coeff 1*(Y^2).coeff 12-
      (Y^2).coeff 10*(4*(a*b+(-2*a^3-4*a*b))-Y.coeff 1*(a^2+2*b))=5*a^13 := by
  have hh (i : ℕ) (hi : 8 < i) : Y.coeff i=0 :=
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hi)
  rw [sq Y,Centered.coeff_conv,Centered.coeff_conv,Centered.coeff_conv]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub]
  simp only [hh 9 (by decide),hh 10 (by decide),hh 11 (by decide),
    hh 12 (by decide),hh 13 (by decide),zero_mul,mul_zero,add_zero,zero_add,
    h.y1,h.y2,h.y3,h.y4,h.y5,h.y6,h.y7,h.y8]
  linear_combination (51*a^13-84*a^11*b+48*a^9*b^2-12*a^7*b^3+14*a^5*b^4+16*a*b^6)*(zero13 (F:=F))

end Linear
end MF01.LastGate.CrossLift
