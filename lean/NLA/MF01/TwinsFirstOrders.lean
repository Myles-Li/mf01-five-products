import NLA.MF01.TwinsAxisResponse

/-! First-order identities at nonzero upper reading, retaining both
the uniform sums and the separate one-sided responses. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


structure AxisOrders (z : Chart r) (H : ResidueField V) (Q : V[X]) (b : ResidueField V) : Prop where
  right7 : AtOrder z.t (z.Q.coeff 7) (12*b)
  right3 : AtOrder z.t ((z.W^2-z.Q).coeff 3) (10*b^3)
  right5 : AtOrder z.t (oddResponse z.Q z.W) (10*b^6)
  left3 : AtOrder z.t ((z.U^2-z.P).coeff 3) (4*z.leftTwo-12*b^3)
  left5 : AtOrder z.t (oddResponse z.P z.U) (b^6-oddOffset H (z.P.map π) (z.U.map π))
  leadJ : AtOrder z.t (z.J.coeff 6) (z.leftTwo-7*b^3)
  leadQ : AtOrder z.t (Q.coeff 6)
    (squareReading H (z.P.map π) (z.U.map π)-squareReading H (z.Q.map π) (z.W.map π))

structure FirstOrders (z : Chart r) (H : ResidueField V) (Q : V[X]) : Prop where
  cubic : AtOrder z.t ((z.U^2-z.P).coeff 3+(z.W^2-z.Q).coeff 3)
    (-4*(innerTwo z.Q z.W-z.leftTwo))
  fifth : AtOrder z.t (oddResponse z.P z.U+oddResponse z.Q z.W)
    (oddOffset H (z.Q.map π) (z.W.map π)-oddOffset H (z.P.map π) (z.U.map π))
  leadJ : AtOrder z.t (z.J.coeff 6-(z.W^2-z.Q).coeff 3) (z.leftTwo+5*innerTwo z.Q z.W)
  leadQ : AtOrder z.t (Q.coeff 6-z.h*oddResponse z.Q z.W)
    (squareReading H (z.P.map π) (z.U.map π)-squareReading H (z.Q.map π) (z.W.map π)+
      squareShift H (z.Q.map π) (z.W.map π))
  axis : ∀ b, HighCenter (z.Q.map π) (z.W.map π) H 0 b → AxisOrders z H Q b

variable [CharP (ResidueField V) 13]

theorem Measured.first_orders (h : Measured z H 0 I Z Q w) : FirstOrders z H Q := by
  refine ⟨h.toInitial.cubic_total,h.response_sum,h.toInitial.lead,h.square_lead,?_⟩
  intro b a
  obtain ⟨h7,h3,hL,hJ⟩ := h.toInitial.axis_orders a
  obtain ⟨hr,ho,hs⟩ := h.toInitial.axis_response a
  refine ⟨h7,h3,hr,hL,?_,hJ,?_⟩
  · obtain ⟨p,hp,hp'⟩ := h.response_sum
    obtain ⟨v,hv,hv'⟩ := hr
    exact ⟨p-v,by linear_combination hp-hv,by rw [map_sub,hp',ho,hv'];ring⟩
  obtain ⟨q,hq,hq'⟩ := h.square_lead
  obtain ⟨v,hv,hv'⟩ := hr
  refine ⟨q+z.h*v,by linear_combination hq+z.h*hv,?_⟩
  rw [map_add,map_mul,hq',hv',h.toInitial.top]
  linear_combination hs

def FirstOrdersPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → MatchedHigh z H w ∧ HighSharp z H w ∧ HighReduced z H ∧ FirstOrders z H Q)

theorem first_orders_pairs (h : RecoveredPairs c) : FirstOrdersPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := matched_high_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  have hj := (mul_eq_zero.mp hh.separate).resolve_left hn
  subst j
  obtain ⟨ha,hb,hc⟩ := hs hn
  exact ⟨ha,hb,hc,hh.first_orders⟩

end MF01.LastGate.ContactLift.Ends.Twins
