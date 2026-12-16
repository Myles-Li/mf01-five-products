import NLA.MF01.TwinsReducedTop

/-! The entire complete quotient has weight at least two in the
visible late branch. The leading quartic depends on one scalar. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure LineData (z : Chart r) (I : V[X]) (w : V) (L : V[X])
    (a : ResidueField V) : Prop where
  divide : I=C (z.t^2)*L
  leading : L.map π=C a*(X^2*(X-1)^2+4*X*(X-1))+
    C (((z.P.map π)^2).coeff 4)*(1-X)
  sixth : a=0 ∨ 2*a*π w= -((z.P.map π)^2).coeff 4*(-z.rhoL-10*π w)

variable [CharP (ResidueField V) 13]

theorem Measured.lineData (h : Measured z H j I Z Q w) (hj : j≠0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : ∃ L a, LineData z I w L a := by
  obtain ⟨l,m,T,b,e,d,ha⟩ := h.affine ((mul_eq_zero.mp h.separate).resolve_right hj)
  obtain ⟨g₀,r₀,hr⟩ := ha.reduce h.toForced hj h4
  refine ⟨_,_,hr.full,hr.leading,?_⟩
  rcases hr.sixth with hz|hz
  · have hg := (mul_eq_zero.mp (hr.top.symm.trans hz)).resolve_left (pow_ne_zero 2 z.live)
    exact .inl (by rw [hg,map_zero])
  exact .inr (by rw [← ha.slope];exact hz)

structure Tilted (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Measured z H j I Z Q w where
  line : j≠0 → ((z.P.map π)^2).coeff 4≠0 → ∃ L a, LineData z I w L a

def TiltedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Tilted z H j I Z Q w

theorem tilted_pairs (h : MeasuredPairs c) : TiltedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.lineData⟩

end MF01.LastGate.ContactLift.Ends.Twins
