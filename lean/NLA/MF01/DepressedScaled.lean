import NLA.MF01.DepressedScaledHigh

/-! Eliminate b = 0 using only the four tail equations and the
    ninth-order scalar equation. No division by d, k, l, or t. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {b c d k l t : F} {Y : F[X]}

namespace Depressed.Scaled

lemma Branch.zero_d (z : Branch Y d k)
    (h17 : Y.coeff 17=l*Y.coeff 4) (h18 : Y.coeff 18=l*Y.coeff 5)
    (h19 : Y.coeff 19=l*Y.coeff 6-t/2) (h20 : Y.coeff 20=l*Y.coeff 7-t/2) : d=0 := by
  have ha : d*Y.coeff 17-6*Y.coeff 18=0 := by
    rw [h17,h18,z.y4,z.y5];ring
  have hb : Y.coeff 20-Y.coeff 19+(3*k-6)*Y.coeff 18=0 := by
    rw [h20,h19,h18,z.y7,z.y6,z.y5];ring
  rw [z.y17,z.y18] at ha
  rw [z.y20,z.y19,z.y18] at hb
  apply eq_zero_of_pow_eq_zero (n:=5)
  linear_combination (1+d+4*d^2-2*k+3*k*d-3*k*d^2)*ha+
    (6+5*d-3*k+2*k*d)*hb+
    (462*d^5-285*d^6+318*d^7-121*d^8+45*d^9-45*k*d^5+39*k*d^6-24*k*d^7+12*k*d^8)*z.line+
    (-17*d^5+41*d^6-13*d^7+7*d^8-2*d^9-174*k*d^5+77*k*d^6-124*k*d^7+30*k*d^8-20*k*d^9)*(zero13 (F:=F))

lemma other_lines (h : scaledTests 0 (k*d) d l t) (hk : k^2+4*k+1=0) : False := by
  obtain ⟨⟨ht,-,-,h17,h18,h19,-⟩,h20,-⟩ := h
  have z := initial hk d
  have hd := z.zero_d h17 h18 h19 h20
  rw [z.y19,z.y6,hd] at h19
  apply div_ne_zero ht two_unit13
  linear_combination h19

end Depressed.Scaled

theorem scaledTests.nonzero_b (h : scaledTests b c d l t) : b≠0 := by
  rintro rfl
  rcases Depressed.Scaled.split_zero h.1.2.2.1 with rfl|⟨k,rfl,hk⟩
  · exact Depressed.Scaled.trivial_line h
  exact Depressed.Scaled.other_lines h hk

end MF01.LastGate
