import NLA.MF01.TwinsPlaneRows

/-! Exclude the nonzero quadratic even input at all relative scales. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem Recovered.pure_even (h : Recovered z H j I Z Q w) (hH : H=0)
    (h4 : (((z.P.map π)^2).coeff 4)≠0) :
    z.leftTwo=0 ∧ ∃ d, d≠0 ∧ Read (z.P.map π) (z.U.map π) (four 0 0 0 d) 0 0 ∧
      (((z.P.map π)^2).coeff 4)=8*d^3 := by
  apply (h.even_cases hH h4).resolve_right
  rintro ⟨ht,b,hb,hr,_,_⟩
  have a : SixInput z b := ⟨h.at_scale hH h4,hb,hr⟩
  obtain ⟨D,hD,hd⟩ := a.first
  obtain ⟨he,hf⟩ := a.middle_plane h.toSilent hH h4
  obtain ⟨hn,R,hQ,hR⟩ := h.square_dominant hH h4 ht
  obtain ⟨hφ,hψ⟩ := phi_outer f.octic hd hR
  have h8 : (8:ResidueField V)≠0 := by
    rw [show (8:ResidueField V)=2^3 by norm_num];exact pow_ne_zero _ two_unit13
  have h3 : (3:ResidueField V)≠0 := by
    exact_mod_cast (show ((3:ℕ):ResidueField V)≠0 from fun hz =>
      (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff _ 13 3).mp hz))
  refine plane_contradiction (D:=project c.B D) (R:=project c.B R)
    z.live hn (h.toInitial.top.trans hH) h.common ?_ ?_ he hf
    (mul_ne_zero h8 (pow_ne_zero _ hb)) ?_ ?_
  · intro i;rw [hD,Quarter.project_scale]
  · rw [phi_map,hφ];exact mul_ne_zero (neg_ne_zero.mpr h3) ht
  · intro i;rw [hQ,Quarter.project_scale]
  rw [phi_map,hψ];exact mul_ne_zero (neg_ne_zero.mpr h8) h4

structure PureEven (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Recovered z H j I Z Q w where
  pure : H=0 → (((z.P.map π)^2).coeff 4)≠0 →
    z.leftTwo=0 ∧ ∃ d, d≠0 ∧ Read (z.P.map π) (z.U.map π) (four 0 0 0 d) 0 0 ∧
      (((z.P.map π)^2).coeff 4)=8*d^3

def PureEvenPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), PureEven z H j I Z Q w

theorem pure_even_pairs (h : RecoveredPairs c) : PureEvenPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.pure_even⟩

end MF01.LastGate.ContactLift.Ends.Twins
