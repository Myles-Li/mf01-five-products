import NLA.MF01.TwinsSquareNext

/-! The only remaining reading required for this profile is the middle column. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure OneTest (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends LastTest z H j I Z Q w where
  last_column : j≠0 → ((z.P.map π)^2).coeff 4≠0 →
    ∃ x L a β η, Single z j I w x L ∧ RamifiedData z x a β η ∧
      NextEntry z.t (project c.B (L^2)) (12*x^25) ∧ ¬NextEntry z.t (project c.B Z) (x^14)

def OneTestPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), OneTest z H j I Z Q w

theorem one_test_pairs [CharP (ResidueField V) 13] (h : TestedPairs c) : OneTestPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,?_⟩
  intro hj h4
  obtain ⟨x,L,a,β,η,hs,hd⟩ := hh.scale hj h4
  exact ⟨x,L,a,β,η,hs,hd,hs.square_next hh hd hj,hs.middle_test hh hd hj h4⟩

end MF01.LastGate.ContactLift.Ends.Twins
