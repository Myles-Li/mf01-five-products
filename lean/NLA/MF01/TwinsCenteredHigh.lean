import NLA.MF01.TwinsCenterReadings

/-! Use a common translation and quadratic parameter on both sides.
The two nonconstant transverse invariants distinguish the same pairs. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

open CrossLift
variable [CharP F 13] {a c t u v : F} {k : ℕ}

lemma center_cubic (h : line a b c=0) :
    ∃ t u : F, a=3*t ∧ b=3*t^2+u ∧ c=t^3+t*u := by
  let t := 9*a
  let u := b-3*t^2
  have hp := Outer.thirteen (R:=F)
  have ha : a=3*t := by unfold t;linear_combination -2*a*hp
  have hb : b=3*t^2+u := by unfold u;ring
  unfold line at h
  rw [ha,hb] at h
  have h7 : (7:F)≠0 := by
    exact_mod_cast (show ((7:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff _ 13 7).mp hz))
  refine ⟨t,u,ha,hb,?_⟩
  apply mul_left_cancel₀ h7
  linear_combination h-(4*t^3+t*u)*hp

structure HighCenter (P U : F[X]) (H t u : F) : Prop where
  live : u≠0
  input : Read P U (highCubic t u) H 0
  roots : CenterCoeffs P U t u
  lower : (U^2-P).coeff 2=7*u^3
  entry : highEntry H P U=2*u^6
  third : rho P U=t^13
  upper : H=10*u^5

lemma Read.centered (h : Read P U (four a b c 0) H 0) (hs : Side k P U H 0)
    (hk : 7<k) (hn : H≠0) (hl : line a b c=0) :
    ∃ t u, HighCenter P U H t u ∧ c=t*(t^2+u) := by
  obtain ⟨t,u,ha,hb,hc⟩ := center_cubic hl
  rw [ha,hb,hc] at h
  change Read P U (highCubic t u) H 0 at h
  have he := h.center_coeffs
  obtain ⟨hB,hE,hρ,hH⟩ := he.readings hs hk
  exact ⟨t,u,⟨fun hz => hn (by rw [hH,hz];ring),h,he,hB,hE,hρ,hH⟩,by rw [hc];ring⟩

lemma center_equal (hu : u≠0) (he : 10*u^5=10*v^5)
    (h : 7*u^3=7*v^3 ∨ 2*u^6=2*v^6) : u=v := by
  have h7 : (7:F)≠0 := by
    exact_mod_cast (show ((7:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff _ 13 7).mp hz))
  have h10 : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff _ 13 10).mp hz))
  have h5 := mul_left_cancel₀ h10 he
  have h6 : u^6=v^6 := by
    rcases h with hh|hh
    · have h3 := mul_left_cancel₀ h7 hh
      linear_combination (u^3+v^3)*h3
    exact mul_left_cancel₀ two_unit13 hh
  apply mul_left_cancel₀ (pow_ne_zero 5 hu)
  linear_combination h6-v*h5

end MF01.LastGate.ContactLift.Ends.Twins
