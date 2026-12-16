import NLA.MF01.TwinsLowProduct

/-! Derive the two readings without lifting any residue-field equality
back to an equality in the valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


variable [CharP (ResidueField V) 13]

theorem Single.middle_left (s : Single z j I w x L) (d : RamifiedData z x a β η)
    (m : CubicData z x a) (h : LowReading z.t Z (z.P^2) z.U g.R (r.lower.Q*L)) :
    ThreeRows z.t Z (6*x^14) (4*a^13) (9*x^14) := by
  obtain ⟨p,q,k,h1,h2,h3⟩ := h
  obtain ⟨u,v,hu,hv,hc⟩ := m.left
  obtain ⟨e,he,he'⟩ := m.opposite.1
  obtain ⟨hn,hn'⟩ := s.product_left
  let b := (z.P^2).coeff 2*g.R.coeff 0-z.U.coeff 2*(r.lower.Q*L).coeff 0+z.t*q
  let y := v+(z.P^2).coeff 3*e-u*(r.lower.Q*L).coeff 0+
    ((z.P^2).coeff 2*g.R.coeff 1-z.U.coeff 2*(r.lower.Q*L).coeff 1)+z.t*k
  refine ⟨p,b,y,h1,?_,?_,?_,?_⟩
  · rw [h2];unfold b;ring
  · simp only [b,he,map_add,map_sub,map_mul,map_one,z.small,m.left2,m.u2,hn]
    linear_combination -x^14*(Outer.thirteen (R:=ResidueField V))
  · rw [h3,hu,he];unfold y;linear_combination hv
  simp only [y,hv,map_add,map_mul,map_sub,map_ofNat,map_pow,d.lift,z.small,he',hn,hn',
    m.left2,m.u2,(opposite_linear g).1]
  linear_combination hc

theorem Single.middle_right (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) (m : CubicData z x a)
    (hh : LowReading z.t (taylor 1 Z+C w) (z.Q^2) z.W (taylor 1 g.L)
      (taylor 1 r.lower.P*taylor 1 L)) :
    ThreeRows z.t (taylor 1 Z+C w) (x^14) (a^13) (11*x^14) := by
  obtain ⟨p,q,k,h1,h2,h3⟩ := hh
  obtain ⟨v,hv⟩ := m.right
  obtain ⟨e,he,he'⟩ := m.opposite.2
  obtain ⟨⟨u,hu,hu'⟩,hn⟩ := s.product_right h d hj
  let b := (z.Q^2).coeff 2*(taylor 1 g.L).coeff 0-
    z.W.coeff 2*(taylor 1 r.lower.P*taylor 1 L).coeff 0+z.t*q
  let y := z.t*v+(z.Q^2).coeff 3*e-z.W.coeff 3*u+
    ((z.Q^2).coeff 2*(taylor 1 g.L).coeff 1-
     z.W.coeff 2*(taylor 1 r.lower.P*taylor 1 L).coeff 1)+z.t*k
  refine ⟨p,b,y,h1,?_,?_,?_,?_⟩
  · rw [h2];unfold b;ring
  · simp only [b,he,hu,map_add,map_sub,map_mul,map_one,z.small,m.right2];ring
  · rw [h3,hu,he];unfold y;linear_combination hv
  simp only [y,map_add,map_mul,map_sub,z.small,he',hu',hn,m.w3,m.right2,(opposite_linear g).2]
  linear_combination -5*x^14*(Outer.thirteen (R:=ResidueField V))

theorem Single.middle_next (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) :
    NextEntry z.t (project c.B Z) (x^14) := by
  have m := s.cubic_data h d hj
  obtain ⟨hl,hr⟩ := h.full.low_rows s.data.divide
  exact middle_entry z.small h.full.degree (s.middle_left d m hl) (s.middle_right h d hj m hr)

theorem OneTest.fourth_zero (h : OneTest z H j I Z Q w) (hj : j≠0) :
    ((z.P.map π)^2).coeff 4=0 := by
  by_contra h4
  obtain ⟨x,L,a,β,η,s,d,_,hno⟩ := h.last_column hj h4
  exact hno (s.middle_next h d hj)

end MF01.LastGate.ContactLift.Ends.Twins
