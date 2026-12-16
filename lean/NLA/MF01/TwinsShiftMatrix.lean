import NLA.MF01.TwinsShiftRows

/-! The three-by-three odd system has determinant 152 after factoring
the powers of the nonzero quadratic parameter. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13] {u k v : F}

structure ShiftMatrix (b u k x y v : F) : Prop where
  lower : 10*b*x-y=k*(28*b^3-12*u^3)
  upper : 2*(9*b^3*x+8*b^2*y+7*b*v)=k*(100*b^5)
  odd : 4*(9*b^4*x+9*b^3*y+8*b^2*v)=k*(u^6-11*b^6)

lemma ShiftMatrix.solve (h : ShiftMatrix b u k x y v) :
    b^4*x=k*(-2*b^3*u^3-3*u^6-4*b^6) ∧ b^3*y=k*(5*b^3*u^3-4*u^6-3*b^6) ∧
    b^2*v=k*(-5*b^3*u^3+u^6-b^6) := by
  have hp := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_⟩
  · linear_combination 11*b^3*h.lower+5*b*h.upper+10*h.odd+
      (-43*b^4*x-33*b^3*y-30*b^2*v+54*k*b^6-10*k*b^3*u^3+k*u^6)*hp
  · linear_combination 5*b^3*h.lower+11*b*h.upper+9*h.odd+
      (-44*b^4*x-38*b^3*y-34*b^2*v+88*k*b^6-5*k*b^3*u^3+k*u^6)*hp
  linear_combination 8*b^3*h.lower+8*b*h.upper+h.odd+
    (-20*b^4*x-12*b^3*y-11*b^2*v+78*k*b^6-7*k*b^3*u^3)*hp

lemma ShiftMatrix.live (h : ShiftMatrix b u k x y v) (hb : b≠0)
    (hn : k≠0 ∨ x≠0 ∨ y≠0 ∨ v≠0) : k≠0 := by
  rintro rfl
  obtain ⟨h1,h2,h3⟩ := h.solve
  rw [zero_mul] at h1 h2 h3
  simp only [(mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hb),
    (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hb),
    (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hb),ne_eq,not_true_eq_false,or_self] at hn

omit [CharP F 13] in
lemma ShiftMatrix.normal (h : ShiftMatrix b u k x y v) (hk : k≠0) :
    ShiftMatrix b u 1 (x/k) (y/k) (v/k) := by
  refine ⟨?_,?_,?_⟩
  · field_simp;linear_combination h.lower
  · field_simp;linear_combination h.upper
  field_simp;linear_combination h.odd

end MF01.LastGate.ContactLift.Ends.Twins
