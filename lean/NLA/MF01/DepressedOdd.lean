import NLA.MF01.DepressedSeriesHigh

/-! Two cubic constraints on c²/b³, followed by an explicit Bézout
    identity. No assumption on the residue degree or on G is used. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13]
  {T Y A G : F[X]} {b c d t lam : F}

namespace Series

lemma nonzero_b (hc : c≠0) (hd : 3*b*d+3*c^2-b^3=0) : b≠0 := by
  have hn : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
  rintro rfl
  rw [mul_zero,zero_mul,zero_add,zero_pow (by decide),sub_zero] at hd
  exact mul_ne_zero hn (pow_ne_zero 2 hc) hd

lemma bezout (h1 : 1+6*t+4*t^2-4*t^3=0) (h2 : -2+5*t+6*t^2-t^3=0) : False := by
  apply (one_ne_zero : (1:F)≠0)
  linear_combination (5+6*t-3*t^2)*h1+(2-3*t-t^2)*h2-
    (4*t+4*t^2-3*t^3-3*t^4+t^5)*(zero13 (F:=F))

lemma Initial.exclude (z : Initial Y b c t) (hb : b≠0) (ht : t≠0)
    (h17 : Y.coeff 17=lam*Y.coeff 4) (h18 : Y.coeff 18=lam*Y.coeff 5)
    (h19 : Y.coeff 19=lam*Y.coeff 6) : False := by
  have he1 : Y.coeff 17*Y.coeff 5-Y.coeff 18*Y.coeff 4=0 := by
    rw [h17,h18];ring
  have he2 : Y.coeff 18*Y.coeff 6-Y.coeff 19*Y.coeff 5=0 := by
    rw [h18,h19];ring
  rw [z.y17,z.y5,z.y18,z.y4] at he1
  rw [z.y18,z.y6,z.y19,z.y5] at he2
  apply bezout (t:=t)
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 11 hb) (pow_ne_zero 2 ht))
    linear_combination he1-b^8*5*(-2*t+5*t^2+5*t^3)*z.balance+
      b^11*(-t^2-t^3+3*t^4+2*t^5)*(zero13 (F:=F))
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 hb) (pow_ne_zero 2 ht))
  linear_combination he2+b^9*5*(5*t+6*t^2+t^3+t^4)*z.balance+
    b^12*(3*t^2+3*t^3-3*t^4-2*t^5)*(zero13 (F:=F))

end Series

theorem Data.c_zero (h : Data T Y A G 0 lam)
    (he : T.coeff 5=4*T.coeff 2*T.coeff 3)
    (hf : T.coeff 6= -4*T.coeff 2*T.coeff 4-2*(T.coeff 3)^2-2*(T.coeff 2)^3)
    (hd : T.coeff 3*(3*T.coeff 2*T.coeff 4+3*(T.coeff 3)^2-(T.coeff 2)^3)=0) :
    T.coeff 3=0 := by
  by_contra hc
  have herr := (mul_eq_zero.mp hd).resolve_left hc
  have hb := Series.nonzero_b hc herr
  let t := (T.coeff 3)^2/(T.coeff 2)^3
  have ht : t≠0 := div_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 3 hb)
  have hz : (T.coeff 3)^2=(T.coeff 2)^3*t :=
    (mul_div_cancel₀ _ (pow_ne_zero 3 hb)).symm
  have z := Series.initial h hb hz he hf herr
  apply z.exclude hb ht h.c17 h.c18
  simpa only [zero_div,sub_zero] using h.c19

end MF01.LastGate.Depressed
