import NLA.MF01.ParamSingProof

/-! Homogeneous singular chart. All identities are multiplied through by
the common denominator, including when that denominator vanishes. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]
namespace Relations

omit [CharP F 13] in
lemma divide_weight {c d e f w : F} (hw : w≠0)
    (h : Relations (-3*w^2) c d e f 1 w) :
    Relations (-3) (c/w^3) (d/w^4) (e/w^5) (f/w^6) 1 1 := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩
  · unfold balance at h1 ⊢
    field_simp
    linear_combination h1
  · unfold moment at h2 ⊢
    field_simp
    linear_combination h2
  unfold ninthC at h3 ⊢
  field_simp
  linear_combination h3

def den (x : F) := x^3+6*x^2-6

theorem through_den {x d e f : F} (h : Relations (-3) x d e f 1 1) :
    den x*d=3*x^4+4*x^3+3*x^2+2*x-6 ∧
    den x*e= -2*x^5+6*x^4+2*x^3-2*x^2+6*x ∧
    den x*f= -4*x^5-x^4-6*x^3+2*x^2-6*x-6 := by
  have ha : 4*d*x+18*d+x^2-24*x-135=0 := by
    have h0 := h.solve.1
    unfold delta numE at h0
    linear_combination -h0
  obtain ⟨h1,-,h3⟩ := h
  unfold balance at h1
  unfold ninthC at h3
  have hb : -3*d*e-27*d*x+5*e*x-108*e+5*x^3-18*x^2+540*x=0 := by
    linear_combination 3*h3-x*h1
  unfold den
  have hd : (x^3+6*x^2-6)*d=3*x^4+4*x^3+3*x^2+2*x-6 := by
    linear_combination -3*(x+4)^2*ha+
      (d*x^3+12*d*x^2+48*d*x+66*d-4*x^3-72*x^2-338*x-498)*(zero13 (F:=F))
  have he : (x^3+6*x^2-6)*e= -2*x^5+6*x^4+2*x^3-2*x^2+6*x := by
    linear_combination 4*(x-2)*((4*x+18)*hb+(3*e+27*x)*ha)+
      (-7*e*x^3+142*e*x^2+468*e*x-1446*e-6*x^5-2*x^4-338*x^3-
       1138*x^2+3738*x)*(zero13 (F:=F))
  refine ⟨hd,he,?_⟩
  linear_combination 4*((x^3+6*x^2-6)*h1+5*he+18*hd)+
    (f*x^3+6*f*x^2-6*f-4*x^5+13*x^4+34*x^3+270*x^2+54*x-282)*(zero13 (F:=F))

theorem not_minus_four {x d e f : F} (h : Relations (-3) x d e f 1 1) :
    x+4≠0 := by
  intro hx
  have hh := h.through_den.2.1
  rw [eq_neg_of_add_eq_zero_left hx,den] at hh
  have he : (6:F)=0 := by linear_combination hh+(-2*e+262)*(zero13 (F:=F))
  exact (by decide : ¬13∣6) ((CharP.cast_eq_zero_iff F 13 _).mp (by exact_mod_cast he : ((6:ℕ):F)=0))

end Relations
end MF01.LastGate
