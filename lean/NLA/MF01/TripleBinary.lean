import NLA.MF01.TripleModel

/-! The first four low constraints for the square direction reduce
to two binary forms, before using any lifting information. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple

variable {F : Type*} [Field F] [CharP F 13]
variable {a b c e j : F}

structure Shape (a b : F) : Prop where
  lead : a≠0
  constant : a^2+2*b≠0
  distinct : 2*b-a^2≠0
  lower : 4*a*b^2*(b-a^2)=0 → b=0

lemma shape_binary (h : b*(2*a^4-6*a^2*b+b^2)=0) (hn : a≠0 ∨ b≠0) :
    Shape a b := by
  have ha : a≠0 := by
    intro ha
    have hb := hn.resolve_left (not_not.mpr ha)
    rw [ha] at h
    exact pow_ne_zero 3 hb (by linear_combination h)
  have h3 : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun h => (by decide : ¬13∣3)
      ((CharP.cast_eq_zero_iff F 13 3).mp h))
  have h21 : (21:F)≠0 := by
    exact_mod_cast (show ((21:ℕ):F)≠0 from fun h => (by decide : ¬13∣21)
      ((CharP.cast_eq_zero_iff F 13 21).mp h))
  by_cases hb : b=0
  · rw [hb]
    exact ⟨ha,by simpa using pow_ne_zero 2 ha,by simpa using pow_ne_zero 2 ha,fun _ => rfl⟩
  have he := (mul_eq_zero.mp h).resolve_left hb
  refine ⟨ha,?_,?_,?_⟩
  · intro hk
    apply mul_ne_zero h21 (pow_ne_zero 4 ha)
    linear_combination 4*he+(13*a^2-2*b)*hk
  · intro hk
    apply mul_ne_zero h3 (pow_ne_zero 4 ha)
    linear_combination -4*he+(-11*a^2+2*b)*hk
  intro hl
  have h4 : (4:F)≠0 := by
    exact_mod_cast (show ((4:ℕ):F)≠0 from fun h => (by decide : ¬13∣4)
      ((CharP.cast_eq_zero_iff F 13 4).mp h))
  have hz := (mul_eq_zero.mp hl).resolve_left (mul_ne_zero (mul_ne_zero h4 ha) (pow_ne_zero 2 hb))
  exfalso
  apply mul_ne_zero h3 (pow_ne_zero 4 ha)
  linear_combination -he+(b-5*a^2)*hz

lemma scalars (h7 : 2*c+2*a*b=0) (h6 : 2*e+2*a*c+b^2=0)
    (h5 : 2*j+2*a*e+2*b*c=0) (h4 : 2*a*j+2*b*e+c^2=0)
    (hn : a≠0 ∨ b≠0) :
    Shape a b ∧ (2*b*j+2*c*e=0 → b=0) := by
  have hc : c= -(a*b) := by
    apply mul_left_cancel₀ two_unit13
    linear_combination h7
  subst c
  have he : b*(2*a^4-6*a^2*b+b^2)=0 := by
    linear_combination -h4+a*h5+(b-a^2)*h6
  have hs := shape_binary he hn
  refine ⟨hs,fun h3 => hs.lower ?_⟩
  linear_combination h3-b*h5+2*a*b*h6

end MF01.LastGate.ContactLift.Ends.Triple
