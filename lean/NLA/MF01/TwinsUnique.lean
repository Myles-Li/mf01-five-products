import NLA.MF01.TwinsSingleProfile

/-! A single normalized profile for the late quartic with a visible
lower error. This remains only a necessary condition. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure Single (z : Chart r) (j : ResidueField V) (I : V[X]) (w : V)
    (x : ResidueField V) (L : V[X]) : Prop where
  live : x≠0
  left : Read (z.P.map π) (z.U.map π) (four 0 (-2*x^2) (4*x^3) (3*x^4)) 0 (-j)
  right : Read (z.Q.map π) (z.W.map π) (two x 0) 0 j
  low : j=3*x^5
  value : π w=3*x^13
  leftThird : z.rhoL=4*x^13
  rightThird : z.rhoR=x^13
  leftFourth : ((z.P.map π)^2).coeff 4=3*x^12
  data : LineData z I w L (4*x^12)

variable [CharP (ResidueField V) 13]

theorem Tilted.single (h : Tilted z H j I Z Q w) (hj : j≠0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : ∃ x L, Single z j I w x L := by
  have hH := (mul_eq_zero.mp h.separate).resolve_right hj
  subst H
  obtain ⟨L,a,ha⟩ := h.line hj h4
  obtain ⟨hg,hl,hr⟩ := ha.tangent h hj h4
  obtain ⟨x,hx,hs,hj',hR,hw,hL⟩ := marked_scale h.right hj (h.live_value hj h4) hr
  have h5 := h.highL
  rw [Chart.l,← coeff_map,Polynomial.map_pow,mul_zero] at h5
  obtain ⟨hp,hu⟩ := (h.cases rfl).2.resolve h.left hj h4
    ((mul_eq_zero.mp h5).resolve_left two_unit13) hx hj' (hl.trans hL)
  have he : a=4*x^12 := by
    apply mul_left_cancel₀ (show (4:ResidueField V)≠0 by
      rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13)
    linear_combination hg+hu-x^12*(Outer.thirteen (R:=ResidueField V))
  rw [he] at ha
  exact ⟨x,L,hx,hp,hs,hj',hw,hl.trans hL,hR,hu,ha⟩

structure UniqueCase (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Tilted z H j I Z Q w where
  profile : j≠0 → ((z.P.map π)^2).coeff 4≠0 → ∃ x L, Single z j I w x L

def SinglePairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), UniqueCase z H j I Z Q w

theorem single_pairs (h : TiltedPairs c) : SinglePairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.single⟩

end MF01.LastGate.ContactLift.Ends.Twins
