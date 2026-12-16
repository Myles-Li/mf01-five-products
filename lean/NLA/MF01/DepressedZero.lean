import NLA.MF01.DepressedZeroHigh

/-! Eliminate the zero-gap, nonzero-θ branch over every field of
    characteristic 13. No normalization by a square root is used. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13]
  {T Y A G : F[X]} {b c s θ lam : F}
namespace Zero

lemma bezout (hp : 4*s-3*s^2+5*s^3+5*s^4+6*s^5+4*s^6-4*s^7=0)
    (hr : -2*s+6*s^2-4*s^3-6*s^4-5*s^5+5*s^6-s^7+3*s^8=0) : s=0 := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (two_unit13 (F:=F)))
  linear_combination (-2+s-s^2-6*s^3+s^5-6*s^6)*hp+
    (-3-4*s+5*s^2+6*s^3-2*s^4+5*s^5)*hr+
    (3*s^3-2*s^4-5*s^5+8*s^6+7*s^7+3*s^8+4*s^9+2*s^10-s^11+3*s^12-3*s^13)*
      (zero13 (F:=F))

lemma Initial.force_zero (z : Initial Y b c s) (hb : b≠0)
    (h17 : Y.coeff 17=lam*Y.coeff 4) (h18 : Y.coeff 18=lam*Y.coeff 5)
    (h20 : Y.coeff 20=lam*Y.coeff 7) : s=0 := by
  have he1 : c*Y.coeff 17-6*b*Y.coeff 18=0 := by
    rw [h17,h18,z.y4,z.y5]
    ring
  have he2 : Y.coeff 20-3*b*Y.coeff 18=0 := by
    rw [h20,h18,z.y7,z.y5]
    ring
  rw [z.y17,z.y18] at he1
  rw [z.y20,z.y18] at he2
  apply bezout
  · apply mul_left_cancel₀ (pow_ne_zero 10 hb)
    linear_combination he1-b^7*(-2*s-6*s^2-5*s^3-4*s^4+3*s^5)*z.balance+
      b^10*(s^2-3*s^3+s^4+4*s^5+2*s^6-4*s^7)*(zero13 (F:=F))
  apply mul_left_cancel₀ (pow_ne_zero 10 hb)
  linear_combination he2+b^10*(2*s^2-s^3+s^5-s^7)*(zero13 (F:=F))

end Zero

theorem Data.no_zero_gap (h : Data T Y A G θ lam) (ht : θ≠0) (hg : G.coeff 0=0) : False := by
  obtain ⟨s,hb,z⟩ := Zero.initial h ht hg
  have hs := z.force_zero hb h.c17 h.c18 (Zero.row20 h hg)
  apply Zero.hit h ht
  · rw [z.y19,hs]
    norm_num
  rw [z.y6,hs]
  norm_num

end MF01.LastGate.Depressed
