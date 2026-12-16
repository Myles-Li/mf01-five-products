import NLA.MF01.TwinsMiddleNext

/-! A nonzero fourth coefficient on the late left side forces an even input
and a pure power on the right. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure Silent (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends OneTest z H j I Z Q w where
  vanish : j≠0 → ((z.P.map π)^2).coeff 4=0
  even_form : H=0 → ((z.P.map π)^2).coeff 4≠0 →
    j=0 ∧ z.Q.map π=X^8 ∧ ∃ b d, d≠0 ∧ (b=0 ∨ d=6*b^2) ∧
      Read (z.P.map π) (z.U.map π) (four 0 b 0 d) 0 0

def SilentPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Silent z H j I Z Q w

theorem silent_pairs [CharP (ResidueField V) 13] (h : OneTestPairs c) : SilentPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.fourth_zero,?_⟩
  intro hH h4
  have hj : j=0 := by
    by_contra hn
    exact h4 (hh.fourth_zero hn)
  subst H
  subst j
  have hq := hh.right.quiet rfl rfl
  obtain ⟨a,b,k,d,hr,_,_,he⟩ := (hh.cases rfl).2.exactForm
  rw [neg_zero] at hr he
  obtain ⟨_,ha,hd,hc⟩ := he.resolve_right (fun hn => h4 hn.1)
  obtain ⟨hk,_,hb⟩ := hc.resolve_right (fun hn => hn.2.2.2.2.2 rfl)
  subst a
  subst k
  exact ⟨rfl,hq,b,d,hd,hb,hr⟩

end MF01.LastGate.ContactLift.Ends.Twins
