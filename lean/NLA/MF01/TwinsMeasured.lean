import NLA.MF01.TwinsLowAffine

/-! Package the two endpoint equations for every profile and the
affine coefficients for the whole late branch. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure AffineData (z : Chart r) (I : V[X]) (l m : V) (T : V[X])
    (b e d : V) : Prop where
  basis : Basis z.t c.B l m T
  small : π z.h=0
  shape : I=C z.h*quadBase l m^2+C b*quadBase l m+C (z.t^2*e)*X+C (z.t^2*d)
  delay : ∃ β : V, b=z.t*β ∧ π β=0
  slope : π e= -((z.P.map π)^2).coeff 4
  constant : π d=((z.P.map π)^2).coeff 4

variable [CharP (ResidueField V) 13]

theorem Forced.affine (h : Forced z H j I Z Q w) (hH : H=0) :
    ∃ l m T b e d, AffineData z I l m T b e d := by
  obtain ⟨x,y,u,v,hb⟩ := h.both
  obtain ⟨hy,_,hu,hx⟩ := hb.late h.toLate hH
  obtain ⟨l,m,T,hp⟩ := z.basis
  obtain ⟨b,a,k,hi⟩ := h.full.expand hp
  have hh := h.toInitial.top.trans hH
  obtain ⟨β,e,d,hβ,hβ0,rfl,he,rfl,hd⟩ := low_affine hb.left.constant hb.left.linear
    hb.right.constant z.small hh hy hu hp.linear hp.constant hi
  exact ⟨l,m,T,b,e,d,hp,hh,hi,⟨β,hβ,hβ0⟩,he.trans (congrArg Neg.neg hx),hd.trans hx⟩

structure Measured (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Forced z H j I Z Q w where
  endpoints : ∃ x y u v, Both z H I x y u v
  affine : H=0 → ∃ l m T b e d, AffineData z I l m T b e d

def MeasuredPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Measured z H j I Z Q w

theorem measured_pairs (h : ForcedPairs c) : MeasuredPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.both,hh.affine⟩

end MF01.LastGate.ContactLift.Ends.Twins
