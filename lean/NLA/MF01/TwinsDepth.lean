import NLA.MF01.TwinsMinorFirst

/-! Package the exact three-column restriction with the earlier
classification. No local profile has been discarded here. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


structure Depth (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Catalog z H j where
  full : Chart.Layer z I Z w
  square : I^2-C (z.h^2)*c.B=C z.t*Q
  smallQ : Q.map π=0
  common : Common (project c.B z.J) (project c.B Z) (project c.B Q) 1 1
  minor : π (2*(project c.B z.J .sixth*project c.B Z .fifth-
    project c.B z.J .fifth*project c.B Z .sixth))=j*π w
  forced : j≠0 → π w≠0 → ∀ (q : V) (D : Row → V), q≠0 → (∀ i, project c.B Q i=q*D i) →
    ∃ s : V, ∀ i, D i=2*s*project c.B Z i-q*s^2*project c.B z.J i

variable [CharP (ResidueField V) 13] {z : Chart r} {H j : ResidueField V}

theorem Catalog.depth (h : Catalog z H j) :
    ∃ I Z Q w, Depth z H j I Z Q w := by
  obtain ⟨I,Z,w,l⟩ := z.layer
  obtain ⟨Q,hq,hq0⟩ := l.nextQ h.toBalance
  refine ⟨I,Z,Q,w,h,l,hq,hq0,?_,h.toInitial.first_minor l,
    fun hj hw _ _ hp he => l.refineQ h.toInitial hj hw hq hp he⟩
  simpa only [Common,one_mul] using l.conic hq

def DeepPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Depth z H j I Z Q w

theorem deep_pairs (h : AllPairs c) : DeepPairs c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := h
  exact ⟨f,g,r,z,H,j,hh.depth⟩

end MF01.LastGate.ContactLift.Ends.Twins
