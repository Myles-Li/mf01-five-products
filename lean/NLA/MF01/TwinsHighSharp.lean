import NLA.MF01.TwinsDeepSixth

/-! Outside the two coincidence loci the right input is even and
the two normalized cubics vanish separately. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable [CharP (ResidueField V) 13]

def HighSharp (z : Chart r) (H : ResidueField V) (w : V) : Prop :=
  z.leftTwo=innerTwo z.Q z.W ∨
  highEntry H (z.P.map π) (z.U.map π)=highEntry H (z.Q.map π) (z.W.map π) ∨
  (z.rhoL=0 ∧ z.rhoR=0 ∧ AtOrder z.t w 0 ∧
    ∃ y, y≠0 ∧ ShortTwo (z.Q.map π) (z.W.map π) 0 y ∧
      innerTwo z.Q z.W=7*y^3 ∧ H=10*y^5)

theorem Measured.high_sharp (h : Measured z H j I Z Q w) (hn : H≠0) :
    HighSharp z H w := by
  have hj := (mul_eq_zero.mp h.separate).resolve_left hn
  obtain ⟨l,m,T,hb⟩ := z.basis
  obtain ⟨k,hk,_,ha,hc⟩ := h.toInitial.first_transverse hb
  obtain ⟨x,y,u,v,hv⟩ := h.endpoints
  obtain ⟨L,R,hj',hL,hR⟩ := h.square_jets hv
  obtain ⟨hq,hr⟩ := hj'.transverse_read h.square_degree z.small hk hb.exact7
  have hz : π (Q.coeff 6)=0 := by rw [← coeff_map,h.smallQ,coeff_zero]
  rw [hj,mul_zero,sub_zero] at ha
  rw [hz,mul_zero,sub_zero] at hq
  by_cases h1 : innerTwo z.Q z.W-z.leftTwo=0
  · exact .inl (sub_eq_zero.mp h1).symm
  by_cases h2 : π (R.coeff 2)-π (L.coeff 2)=0
  · right;left
    have hl := h.highL
    have ht := h.highR
    rw [Chart.l,← coeff_map,Polynomial.map_pow] at hl
    rw [Chart.q,← coeff_map,Polynomial.map_pow] at ht
    rw [← coeff_map,← coeff_map,hL,hR] at h2
    apply mul_left_cancel₀ hn
    rw [← hv.left.entry hl,← hv.right.entry ht,sub_eq_zero.mp h2]
  obtain ⟨hρ,hσ,hw⟩ := h.deep_result hj hb ha hc.dvd hq hr.dvd h1 h2
  refine .inr (.inr ⟨hρ,hσ,hw,?_⟩)
  rcases h.high_right hn with ⟨a,hn,hr,he,hh,_⟩|⟨a,ha,_,_,_,he⟩
  · exact ⟨a,hn,hr,he,hh⟩
  have h9 : (9:ResidueField V)≠0 := by
    rw [show (9:ResidueField V)=3^2 by norm_num];exact pow_ne_zero _ three_live
  exact (mul_ne_zero h9 (pow_ne_zero 13 ha) (he.symm.trans hσ)).elim

def SharpPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → HighRight z H ∧ HighReduced z H ∧ HighSharp z H w)

theorem sharp_pairs (h : RecoveredPairs c) : SharpPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := reduced_high_pairs h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,fun hn =>
    ⟨(hs hn).1,(hs hn).2,hh.high_sharp hn⟩⟩

end MF01.LastGate.ContactLift.Ends.Twins
