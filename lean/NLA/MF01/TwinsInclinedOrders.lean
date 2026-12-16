import NLA.MF01.TwinsInclinedTail

/-! The two responses on any common divisor of the zoom and 13. The
units multiplying the characteristic correction are both explicit. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {δ k d l : V} {a : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma Initial.inclined_orders (h : Initial z H 0)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) (ha : a≠0)
    (ht : z.t=δ*k) (hd : (13:V)=δ*d) :
    AtOrder δ ((z.W^2-z.Q).coeff 3) (π k*(10*(-a^2)^3)+3*a^5*π d) ∧
    AtOrder δ (oddResponse z.Q z.W) (π k*(9*a^12)-9*a^11*π d) := by
  obtain ⟨u,v,hu,hv,h7,h3,h5⟩ := z.inclined_tail r₀
  obtain ⟨h7a,h7b,h3a,h3b,h5a,h5b⟩ := inclined_weights hu hv
  obtain ⟨s,hs,hs'⟩ := h.nextR
  have hp := Outer.thirteen (R:=ResidueField V)
  have h11 : (11:ResidueField V)≠0 := by
    exact_mod_cast (show ((11:ℕ):ResidueField V)≠0 from fun hz =>
      (by decide : ¬13∣11) ((CharP.cast_eq_zero_iff _ 13 11).mp hz))
  have he : AtOrder δ (v-u^2) (2*a^3*π k-2*a^2*π d) := by
    apply AtOrder.scalar (a:=tail7Lin u v) (y:=k*s-d*(-240*u^9))
    · rw [h7a];exact mul_ne_zero h11 (pow_ne_zero _ ha)
    · rw [ht] at hs
      rw [hd] at h7
      linear_combination hs-h7
    rw [map_sub,map_mul,map_mul π d,hs',r₀.upper,h7a,h7b]
    linear_combination (6*a^10*π k+a^9*π d)*hp
  obtain ⟨m,hm,hm'⟩ := he
  constructor
  · refine ⟨tail3Lin u v*m+d*(14*u^5),by rw [h3,hm,hd];ring,?_⟩
    rw [map_add,map_mul,map_mul π d,h3a,hm',h3b]
    linear_combination (2*a^6*π k-a^5*π d)*hp
  refine ⟨tail5Lin u v*m+d*(-44720*u^11),by rw [h5,hm,hd];ring,?_⟩
  rw [map_add,map_mul,map_mul π d,h5a,hm',h5b]
  linear_combination (a^12*π k-a^11*π d)*hp

lemma HighCenter.inclined_shifts {F : Type*} [Field F] [CharP F 13]
    {P U : F[X]} {a H : F} (h : HighCenter P U H a (-a^2)) :
    oddOffset H P U=10*a^12 ∧ squareShift H P U+H*(9*a^12)=0 := by
  have hp := Outer.thirteen (R:=F)
  have h4 : (P^2).coeff 4=10*a^12 := by
    have he := h.entry
    rw [highEntry,h.roots.u2,h.roots.u3,h.upper] at he
    have h8 : (8:F)≠0 := by rw [show (8:F)=2^3 by norm_num];exact pow_ne_zero _ two_unit13
    apply mul_left_cancel₀ h8
    linear_combination he-6*a^12*hp
  rw [oddOffset,squareShift,squareReading,h.entry,h.roots.u2,h.roots.u3,h4,h.upper]
  constructor
  · linear_combination -570*a^12*hp
  linear_combination -5730*a^22*hp

end MF01.LastGate.ContactLift.Ends.Twins
