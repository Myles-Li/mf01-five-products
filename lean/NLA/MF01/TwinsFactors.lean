import NLA.MF01.TwinsInput

/-! Factor the three coefficients of the uncentered right input.
In particular the two leading global errors cannot both occur. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {H j a b : F}

lemma ninth_two (a b : F) :
    (two a b^7).coeff 9=a*b^2*(b-6*a^2)*(b+3*a^2) := by
  rw [two,quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (3*a^5*b^2+11*a^3*b^3+8*a*b^4)*(Outer.thirteen (R:=F))

lemma tenth_two (a b : F) :
    -2*(two a b^7).coeff 10=10*b^3*(b+2*a^2)*(b+3*a^2) := by
  rw [two,quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-10*a^4*b^3-20*a^2*b^4-4*b^5)*(Outer.thirteen (R:=F))

lemma fifth_two (a b : F) :
    -2*(two a b^10).coeff 5=8*a*(b-6*a^2)*(b+4*a^2) := by
  rw [two,quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-24*a^5-128*a^3*b-56*a*b^2)*(Outer.thirteen (R:=F))

structure Factors (a b H j : F) : Prop where
  ninth : a*b^2*(b-6*a^2)*(b+3*a^2)=0
  high : H=10*b^3*(b+2*a^2)*(b+3*a^2)
  low : j=8*a*(b-6*a^2)*(b+4*a^2)

theorem Read.factors (h : Read P U (two a b) H j) : Factors a b H j :=
  ⟨(ninth_two a b).symm.trans h.ninth,h.high.trans (tenth_two a b),h.low.trans (fifth_two a b)⟩

omit [CharP F 13] in
lemma Factors.separate (h : Factors a b H j) : H*j=0 := by
  rw [h.high,h.low]
  linear_combination 80*b*(b+2*a^2)*(b+4*a^2)*h.ninth

omit [CharP F 13] in
lemma Factors.high_case (h : Factors a b H j) (hH : H≠0) :
    j=0 ∧ b≠0 ∧ (a=0 ∨ b=6*a^2) := by
  have hb : b≠0 := by intro hz;apply hH;rw [h.high,hz];ring
  have hs : b+3*a^2≠0 := fun he => hH (by rw [h.high,he,mul_zero])
  have he := (mul_eq_zero.mp h.ninth).resolve_right hs
  refine ⟨(mul_eq_zero.mp h.separate).resolve_left hH,hb,?_⟩
  rcases mul_eq_zero.mp he with h0|h0
  · exact .inl ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hb))
  exact .inr (sub_eq_zero.mp h0)

omit [CharP F 13] in
lemma Factors.low_case (h : Factors a b H j) (hj : j≠0) :
    H=0 ∧ a≠0 ∧ (b=0 ∨ b= -3*a^2) := by
  have ha : a≠0 := by intro hz;apply hj;rw [h.low,hz];ring
  have hs : b-6*a^2≠0 := fun he => hj (by rw [h.low,he,mul_zero,zero_mul])
  refine ⟨(mul_eq_zero.mp h.separate).resolve_right hj,ha,?_⟩
  rcases mul_eq_zero.mp h.ninth with h0|h0
  · exact .inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_right hs)).resolve_left ha))
  right;linear_combination h0

end MF01.LastGate.ContactLift.Ends.Twins
