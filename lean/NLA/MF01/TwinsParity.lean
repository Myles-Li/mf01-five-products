import NLA.MF01.TwinsUpperUnit

/-! Couple the two even inputs to the second right scale through the lower error. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure Parity (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Nested z H j I Z Q w where
  even_cases : H=0 → ((z.P.map π)^2).coeff 4≠0 → EvenShapes z
  coupled : H=0 → ((z.P.map π)^2).coeff 4≠0 →
    ∃ s v m p q P U, Coupling z I s v m p q P U ∧ Alternatives z v p q P U ∧
      ∃ α : V, z.a=(s^3*m)^2*α ∧ π α≠0

def ParityPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Parity z H j I Z Q w

theorem parity_pairs [CharP (ResidueField V) 13] (h : NestedPairs c) : ParityPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.even_shapes,?_⟩
  intro hH h4
  obtain ⟨s,v,m,p,q,P,U,hr⟩ := hh.second_scale hH h4
  have hc := hr.couple hh.toSilent hH h4
  exact ⟨s,v,m,p,q,P,U,hc,hc.alternatives,hc.unit_upper h4⟩

end MF01.LastGate.ContactLift.Ends.Twins
