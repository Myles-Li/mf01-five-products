import NLA.MF01.TwinsThirdSub

/-! Run three derivative rows backwards. This computes the cubic
coefficient of the late, non-even, genuine quartic profile. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {j : F}


variable [CharP F 13] {b c : F}

lemma Flat.back (h : Flat 0 b c (4*b^2)) (hb : b≠0) (hc : c^2=11*b^3) :
    let T := four 0 b c (4*b^2)^7
    T.coeff 5=3*b*c ∧ T.coeff 7=0 ∧ T.coeff 8=9*b^4 := by
  let T := four 0 b c (4*b^2)^7
  have hp := Outer.thirteen (R:=F)
  have h8 : T.coeff 8=9*b^4 := by
    unfold T
    rw [(Twins.central b c (4*b^2)).1,hc]
    linear_combination -6*b^4*hp
  have h7 : T.coeff 7=0 := by
    have hh := recurrence 0 b c (4*b^2) 7
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h.ninth,h.eleventh] at hh
    have hn : (84:F)≠0 := by
      exact_mod_cast (show ((84:ℕ):F)≠0 from fun hz => (by decide : ¬13∣84)
        ((CharP.cast_eq_zero_iff _ 13 84).mp hz))
    apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 2 hb))
    unfold T
    linear_combination -hh-c*(four 0 b c (4*b^2)^7).coeff 8*hp
  have h6 : T.coeff 6=5*b^3 := by
    have hh := recurrence 0 b c (4*b^2) 6
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h.tenth] at hh
    have hn : (88:F)≠0 := by
      exact_mod_cast (show ((88:ℕ):F)≠0 from fun hz => (by decide : ¬13∣88)
        ((CharP.cast_eq_zero_iff _ 13 88).mp hz))
    apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 2 hb))
    unfold T at h7 h8 ⊢
    rw [h7,h8] at hh
    linear_combination -hh-38*b^5*hp
  refine ⟨?_,h7,h8⟩
  have hh := recurrence 0 b c (4*b^2) 5
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h.ninth] at hh
  have hn : (92:F)≠0 := by
    exact_mod_cast (show ((92:ℕ):F)≠0 from fun hz => (by decide : ¬13∣92)
      ((CharP.cast_eq_zero_iff _ 13 92).mp hz))
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 2 hb))
  unfold T at h6 h7
  rw [h7,h6] at hh
  linear_combination -hh-27*b^3*c*hp

end MF01.LastGate.ContactLift.Ends.Twins
