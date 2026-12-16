import NLA.MF01.TwinsOriginalRows

/-! The lower error at the original scale for both remaining even inputs. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure Recovered (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Unequal z H j I Z Q w where
  at_scale : H=0 → ((z.P.map π)^2).coeff 4≠0 → OriginalRows z

def RecoveredPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w

theorem recovered_pairs [CharP (ResidueField V) 13] (h : UnequalPairs c) : RecoveredPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.original⟩

end MF01.LastGate.ContactLift.Ends.Twins
