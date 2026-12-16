import NLA.MF01.TwinsCentral

/-! The two nonzero-twelfth profiles. Only rows nine and eleven
are needed to determine the exceptional nonsymmetric one. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {a b c d j : F}

lemma central_nonzero (h : Flat 0 b c d) (hd : d≠0) (hc : c≠0) :
    b≠0 ∧ d=4*b^2 ∧ c^2=11*b^3 := by
  have h9 := h.ninth
  have h11 := h.eleventh
  rw [central9] at h9
  rw [central11] at h11
  have ha := (mul_eq_zero.mp h9).resolve_left hc
  have hb := (mul_eq_zero.mp h11).resolve_left hc
  have h4 : (4:F)≠0 := by
    rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  have he : d=4*b^2 := by
    apply mul_left_cancel₀ (mul_ne_zero h4 hd)
    linear_combination 4*hb-3*b*ha-(b^4+2*b^2*d)*(Outer.thirteen (R:=F))
  have hm : b≠0 := by intro he';apply hd;rw [he,he'];ring
  refine ⟨hm,he,?_⟩
  rw [he] at ha
  apply mul_left_cancel₀ h4
  linear_combination -ha-3*b^3*(Outer.thirteen (R:=F))

lemma central_even (h : Flat 0 b 0 d) (ht : (four 0 b 0 d^7).coeff 12≠0) :
    b=0 ∨ d=6*b^2 := by
  have he := h.tenth
  rw [central10] at he
  have hh : d+3*b^2≠0 := by
    intro hx
    have hd : d= -3*b^2 := by linear_combination hx
    apply ht;rw [h.twelfth,hd,central8,mul_zero]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hh)).imp_right sub_eq_zero.mp

theorem Flat.central (h : Flat a b c d) (hr : Read P U (four a b c d) 0 j)
    (ht : (four a b c d^7).coeff 12≠0) :
    a=0 ∧ d≠0 ∧
      ((c=0 ∧ j=0 ∧ (b=0 ∨ d=6*b^2)) ∨
       (b≠0 ∧ c≠0 ∧ d=4*b^2 ∧ c^2=11*b^3 ∧ j=2*b*c ∧ j≠0)) := by
  obtain ⟨ha,hd⟩ := h.live ht
  subst a
  have hj := hr.low
  rw [central5] at hj
  have hj' : j=2*b*c := by linear_combination hj
  refine ⟨rfl,hd,?_⟩
  by_cases hc : c=0
  · subst c
    exact .inl ⟨rfl,by rw [hj',mul_zero],central_even h ht⟩
  obtain ⟨hb,he,he'⟩ := central_nonzero h hd hc
  exact .inr ⟨hb,hc,he,he',hj',hj'.trans_ne (mul_ne_zero (mul_ne_zero two_unit13 hb) hc)⟩

end MF01.LastGate.ContactLift.Ends.Twins
