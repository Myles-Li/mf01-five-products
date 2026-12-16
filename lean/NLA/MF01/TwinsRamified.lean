import NLA.MF01.TwinsRightBranch

/-! Both scale constraints follow from the original unshifted
contact program. No normalization of the value group is used. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}


variable [CharP (ResidueField V) 13]

structure RamifiedData (z : Chart r) (x : ResidueField V) (a β η : V) : Prop where
  lift : π a=x
  exact13 : (13:V)=z.t^2*η
  residue13 : π η=11*x^2
  quadratic : (π β)^2=10*x^6
  full : ∃ U N u v y z₀, Signal z.t z.Q x a (z.t*β) U N u v y z₀ η

theorem Single.ramified (a : Single z j I w x L) (h : UniqueCase z H j I Z Q w)
    (hj : j≠0) : ∃ a β η, RamifiedData z x a β η := by
  obtain ⟨M,hM,h6⟩ := a.right_lead h hj
  have hn : (taylor 1 (C z.a*r.upper.D)).natDegree<8 := by
    rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.upper.degD
  have hH := (mul_eq_zero.mp h.separate).resolve_right hj
  subst H
  obtain ⟨a₀,b,U,N,u,v,y,z₀,η,hη⟩ := z.highR.signal z.fitQ.degree z.fitQ.top hn
    hM h6 a.live h.right a.right a.rightThird
  obtain ⟨β,hβ,hr⟩ := hη.branch z.live (stretch_monic z.fitQ).1 (right_first a.right) a.live
  subst b
  exact ⟨a₀,β,η,hη.linear,hη.thirteen,hη.lead13,hr,U,N,u,v,y,z₀,hη⟩

structure Ramified (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends UniqueCase z H j I Z Q w where
  scale : j≠0 → ((z.P.map π)^2).coeff 4≠0 →
    ∃ x L a β η, Single z j I w x L ∧ RamifiedData z x a β η

def RamifiedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Ramified z H j I Z Q w

theorem ramified_pairs (h : SinglePairs c) : RamifiedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,?_⟩
  intro hj h4
  obtain ⟨x,L,ha⟩ := hh.profile hj h4
  obtain ⟨a,β,η,hr⟩ := ha.ramified hh hj
  exact ⟨x,L,a,β,η,ha,hr⟩

end MF01.LastGate.ContactLift.Ends.Twins
