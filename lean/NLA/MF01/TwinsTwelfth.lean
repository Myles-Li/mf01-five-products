import NLA.MF01.TwinsAxisSlope

/-! In the late branch the twelfth term vanishes on both sides. The
left input is a cubic with a double factor or a quadratic square. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

def LaterInput (z : Chart r) (j : ResidueField V) : Prop :=
  ((z.P.map π)^2).coeff 4=0 ∧ ((z.Q.map π)^2).coeff 4=0 ∧
  ∃ a b c d, Read (z.P.map π) (z.U.map π) (four a b c d) 0 (-j) ∧
    Flat a b c d ∧ LaterCases a b c d (-j)

theorem PureEven.later_exact [CharP (ResidueField V) 13] (h : PureEven z H j I Z Q w)
    (hH : H=0) : LaterInput z j := by
  have h4 : ((z.P.map π)^2).coeff 4=0 := by
    by_contra hn
    obtain ⟨s,v,m,p,q,P,U,d,o⟩ := h.columns hH hn
    exact o.axis_false h.toDepth
  obtain ⟨hq,hp⟩ := h.cases hH
  obtain ⟨a,b,c,d,hr,hf,_,he⟩ := hp.exactForm
  exact ⟨h4,hq,a,b,c,d,hr,hf,(he.resolve_left (fun hn => hn.1 h4)).2⟩

def TwelfthPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j)

theorem twelfth_pairs [CharP (ResidueField V) 13] (h : RecoveredPairs c) : TwelfthPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := pure_even_pairs h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh.toRecovered,hh.later_exact⟩

end MF01.LastGate.ContactLift.Ends.Twins
