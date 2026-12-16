import NLA.MF01.TwinsRezoom

/-! Uniform high rows on the whole late branch and a second scale
on the right when the fourth coefficient survives. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure Nested (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Silent z H j I Z Q w where
  universal_rows : H=0 → Flexible z I
  second_scale : H=0 → ((z.P.map π)^2).coeff 4≠0 →
    ∃ s v m p q P U, Rezoom z I s v m p q P U

def NestedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Nested z H j I Z Q w

theorem nested_pairs [CharP (ResidueField V) 13] (h : SilentPairs c) : NestedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.flexible,?_⟩
  intro hH h4
  exact Flexible.rezoom (hh.flexible hH) h4 (hh.even_form hH h4).2.1

end MF01.LastGate.ContactLift.Ends.Twins
