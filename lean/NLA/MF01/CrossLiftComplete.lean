import NLA.MF01.CrossLiftAxisPair

/-! The CROSS13 conclusion from the original characteristic-zero
    program. Both contact orders need only be at least thirteen. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

theorem impossible : False := by
  obtain ⟨A,s,hL,hs,hz,hp⟩ := h.lock
  apply hp
  have he := h.chart.face.factors
  rw [h.c0] at he
  rcases two_axes h.an h.bn he with hb|hb
  · exact h.chart.parallel (h.chart.independent_six h.an h.c0 hb) hL h.small_level h.en
  obtain ⟨χ,v,L,hχ,hv,h0,hj,h5,hi⟩ := h.leading_j hb hs hz
  obtain ⟨i,hn⟩ : ∃ i : Row, project (r.B.map π) (L.map π) i≠0 := by
    rcases hi with hi|hi
    · exact ⟨.sixth,hi⟩
    exact ⟨.skew,hi⟩
  obtain ⟨u,hu,hh⟩ := h.chart.small_axis h.an hL hχ hv h0 hj h5 hn
  exact h.chart.along_small h.en hu hh

end Axis

theorem Chart.cross (h : Chart r D) :
    D.coeff 0=0 ∧ D.coeff 2*D.coeff 1=0 := by
  refine ⟨h.constant_zero,?_⟩
  by_contra hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ :=
    h.axis (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  exact ha.impossible

theorem Chart.shapes (h : Chart r D) :
    r.Q.map π=X^4*(X+C (D.coeff 2))^2 ∨
    r.Q.map π=X^2*(X^2+C (D.coeff 1))^2 := by
  obtain ⟨hc,he⟩ := h.cross
  rw [h.square]
  have hd := cubic_eq h.monic h.degree
  rw [hc,map_zero,add_zero] at hd
  rcases mul_eq_zero.mp he with ha|hb
  · right
    rw [ha,map_zero,zero_mul,add_zero] at hd
    conv_lhs => rw [hd]
    ring
  left
  rw [hb,map_zero,zero_mul,add_zero] at hd
  conv_lhs => rw [hd]
  ring

theorem regular_cases (hr : Balanced.Regular r) (hz : π r.z≠0) :
    (∃ a, r.Q.map π=X^4*(X+C a)^2) ∨
    (∃ b, r.Q.map π=X^2*(X^2+C b)^2) ∨
    LiftShapes.Quadratic (r.Q.map π) ∨ LiftShapes.Even (r.Q.map π) := by
  rcases split hr hz with ⟨D,h⟩|h
  · rcases h.shapes with hs|hs
    · exact .inl ⟨_,hs⟩
    exact .inr (.inl ⟨_,hs⟩)
  exact .inr (.inr h)

end MF01.LastGate.CrossLift
