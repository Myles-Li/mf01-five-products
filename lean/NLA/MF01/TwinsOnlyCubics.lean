import NLA.MF01.TwinsEvenImpossible

/-! No genuine quartic survives at nonzero upper reading. Both ends
are translated members of one cubic family. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a d u v : ResidueField V}
variable [CharP (ResidueField V) 13]

theorem RegularEven.impossible (a : RegularEven z H w b d u)
    (h : Measured z H 0 I Z Q w) : False := by
  have hm := a.middle_law h
  rw [(a.left.even_middle a.upper h.left.sixth)] at hm
  exact even_law_impossible a.live a.fourth a.right.live
    (a.upper.symm.trans a.right.upper) a.law
    ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero a.live a.fourth))

structure CubicCenters (z : Chart r) (H : ResidueField V) (w : V)
    (a b d u : ResidueField V) : Prop where
  left : HighCenter (z.P.map π) (z.U.map π) H a b
  right : HighCenter (z.Q.map π) (z.W.map π) H d u
  fixed : d*(d^2+u)=0
  value : π w= -2*(a+d)^13
  matchEnds : b=u ∨ (b≠u ∧ a=0 ∧ d=0 ∧ AtOrder z.t w 0)
  inclined : d≠0 → a+d≠0 → AtOrder z.t (13:V) 0

theorem Measured.only_cubics (h : Measured z H 0 I Z Q w) (hn : H≠0)
    (r₀ : RegularHigh z H w) : ∃ a b d u, CubicCenters z H w a b d u := by
  rcases r₀ with ⟨d,u,hd,he,a,b,ha,hb⟩|⟨b,d,u,hv⟩
  · have hm := h.full.row
    rw [Chart.rhoL,Chart.rhoR,ha.third,hd.third] at hm
    have hw : π w= -2*(a+d)^13 := by
      let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
      rw [add_pow_char _ _ 13]
      linear_combination 2*hm-3*π w*(Outer.thirteen (R:=ResidueField V))
    refine ⟨a,b,d,u,ha,hd,he,hw,hb,?_⟩
    intro h1 h2
    have hu := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp he).resolve_left h1)
    subst u
    exact h.characteristic_late hd h1 hn
      (hw.trans_ne (mul_ne_zero (neg_ne_zero.mpr two_unit13) (pow_ne_zero _ h2)))
  exact (hv.impossible h).elim

def OnlyCubicsPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → j=0 ∧ FirstOrders z H Q ∧ ∃ a b d u, CubicCenters z H w a b d u)

theorem only_cubics_pairs (h : RecoveredPairs c) : OnlyCubicsPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := regular_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  obtain ⟨rfl,hg,ho⟩ := hs hn
  exact ⟨rfl,ho,hh.only_cubics hn hg⟩

end MF01.LastGate.ContactLift.Ends.Twins
