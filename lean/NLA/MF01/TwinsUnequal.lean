import NLA.MF01.TwinsEqualConflict

/-! The lower error always starts later. A nonzero left quadratic forces
the original scale to be strictly smaller than the fifth power of the right scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure NarrowEven (z : Chart r) (I : V[X]) (s v m p q : V) (P U : V[X]) : Prop
    extends Coupling z I s v m p q P U where
  cancel : π p*z.leftTwo=0
  lower_delay : ∃ β : V, z.b=s^3*m*β ∧ π β=0
  upper_unit : ∃ α : V, z.a=(s^3*m)^2*α ∧ π α≠0
  choices : (π q=0 ∧ π p=1 ∧ z.leftTwo=0) ∨
    (π q≠0 ∧ π v=0 ∧ innerSix P≠0 ∧ innerThree P U=0)

theorem Coupling.narrow [CharP (ResidueField V) 13] {s v m p q : V} {P U : V[X]}
    (a : Coupling z I s v m p q P U) (h : Parity z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) : NarrowEven z I s v m p q P U := by
  have hz : π p*z.leftTwo=0 := by
    by_contra hn
    obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨b,L,he⟩ := a.equal_fifth (h.even_cases hH h4) (h.universal_rows hH) hp ht
    exact he.false h.toDepth h4 ht
  refine ⟨a,hz,?_,a.unit_upper h4,?_⟩
  · obtain ⟨β,hβ,he⟩ := a.normalized
    rw [hz,map_zero,neg_zero,zero_mul,zero_mul] at he
    exact ⟨β,hβ,C_eq_zero.mp ((mul_eq_zero.mp he).resolve_right f.liveJ)⟩
  rcases a.alternatives with ha|⟨hq,hv,he⟩
  · exact .inl ha
  exact .inr ⟨hq,hv,(he.resolve_right (fun hn => hn.1 hz)).2⟩

structure Unequal (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Parity z H j I Z Q w where
  inner : H=0 → ((z.P.map π)^2).coeff 4≠0 →
    ∃ s v m p q P U, NarrowEven z I s v m p q P U

def UnequalPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Unequal z H j I Z Q w

theorem unequal_pairs [CharP (ResidueField V) 13] (h : ParityPairs c) : UnequalPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,?_⟩
  intro hH h4
  obtain ⟨s,v,m,p,q,P,U,hc,_,_⟩ := hh.coupled hH h4
  exact ⟨s,v,m,p,q,P,U,hc.narrow hh hH h4⟩

end MF01.LastGate.ContactLift.Ends.Twins
