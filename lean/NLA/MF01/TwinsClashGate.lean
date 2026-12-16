import NLA.MF01.TwinsClashRows

/-! The remaining late profile must fail at least one of the
two candidate readings. The readings themselves are separate goals. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure LastTest (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Ramified z H j I Z Q w where
  test : j≠0 → ((z.P.map π)^2).coeff 4≠0 →
    ∀ (x : ResidueField V) (L : V[X]), Single z j I w x L →
      ¬(NextEntry z.t (project c.B Z) (x^14) ∧
        NextEntry z.t (project c.B (L^2)) (12*x^25))

def TestedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), LastTest z H j I Z Q w

theorem tested_pairs [CharP (ResidueField V) 13] (h : RamifiedPairs c) : TestedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,fun hj h4 _ _ ha => ha.incompatible hh hj h4⟩

end MF01.LastGate.ContactLift.Ends.Twins
