import NLA.MF01.DepressedZeroMiddle

/-! Verified weighted coefficients of the formal square root. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero.Initial
variable {F : Type*} [Field F] [CharP F 13] {Y : F[X]} {b c s : F}
  (z : Initial Y b c s)
include z

lemma y17 : Y.coeff 17=b^7*c*(-2*s-6*s^2-5*s^3-4*s^4+3*s^5) := by
  have he := Series.recurrence z.start 16
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 17 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^7*c*(4*s-4*s^2+8*s^3+6*s^4+6*s^5)*(zero13 (F:=F))

lemma y18 : Y.coeff 18=b^9*(6*s^2-3*s^3+2*s^4+6*s^5-s^6-6*s^7) := by
  have he := Series.recurrence z.start 17
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 18 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z,y16 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^6*(-48*s-32*s^2-112*s^3+42*s^4+18*s^5)*z.balance+
    b^9*(-12*s-22*s^2-24*s^3-16*s^4+52*s^5+2*s^6-4*s^7)*(zero13 (F:=F))

lemma y19 : Y.coeff 19=b^8*c*(-3*s+5*s^3+4*s^4-4*s^5+2*s^6) := by
  have he := Series.recurrence z.start 18
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 19 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z,y16 z,y17 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he+
    b^8*c*(-6*s-8*s^2-8*s^3+8*s^4-2*s^5-2*s^6)*(zero13 (F:=F))

lemma y20 : Y.coeff 20=b^10*(-2*s-2*s^2+2*s^6-6*s^7+3*s^8) := by
  have he := Series.recurrence z.start 19
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at he
  rw [z.rest 20 (by decide) (by decide),z.next,y2 z,y3 z,y4 z,y5 z,
    y6 z,y7 z,y8 z,y9 z,y10 z,y11 z,y12 z,
    y13 z,y14 z,y15 z,y16 z,y17 z,y18 z] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination -he-
    b^7*(24*s+154*s^2-50*s^3+6*s^4-40*s^5+4*s^6)*z.balance+
    b^10*(4*s+29*s^2+30*s^3-63*s^4+24*s^5-20*s^6+8*s^7-2*s^8)*(zero13 (F:=F))

end MF01.LastGate.Depressed.Zero.Initial
