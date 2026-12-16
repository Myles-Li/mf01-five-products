import NLA.MF01.TwinsCharacteristic

/-! The left responses are independent of the right center whenever
the left residual cubic vanishes. This applies to the entire even family. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {δ k d l : V} {a : ResidueField V}
variable [CharP (ResidueField V) 13]

structure LeftOrders (z : Chart r) (H : ResidueField V) (Q : V[X]) (b : ResidueField V) : Prop where
  lower : AtOrder z.t ((z.U^2-z.P).coeff 3) (4*z.leftTwo-12*b^3)
  upper : AtOrder z.t (oddResponse z.P z.U) (b^6-oddOffset H (z.P.map π) (z.U.map π))
  leadJ : AtOrder z.t (z.J.coeff 6) (z.leftTwo-7*b^3)
  leadQ : AtOrder z.t (Q.coeff 6)
    (squareReading H (z.P.map π) (z.U.map π)-squareReading H (z.Q.map π) (z.W.map π))

theorem Measured.left_inclined (h : Measured z H 0 I Z Q w)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) (ha : a≠0)
    (hn : H≠0) (hw : π w≠0) : LeftOrders z H Q (-a^2) := by
  obtain ⟨d,hd,hd'⟩ := h.characteristic_late r₀ ha hn hw
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := h.toInitial.inclined_orders r₀ ha (mul_one _).symm hd
  rw [hd',map_one,one_mul,mul_zero,add_zero] at hu'
  rw [hd',map_one,one_mul,mul_zero,sub_zero] at hv'
  obtain ⟨hh,hs⟩ := r₀.inclined_shifts
  obtain ⟨x,hx,hx'⟩ := h.toInitial.cubic_total
  obtain ⟨y,hy,hy'⟩ := h.response_sum
  obtain ⟨i₀,hi,hi'⟩ := h.toInitial.lead
  obtain ⟨q,hq,hq'⟩ := h.square_lead
  have hp := Outer.thirteen (R:=ResidueField V)
  refine ⟨⟨x-u,by linear_combination hx-hu,?_⟩,
    ⟨y-v,by linear_combination hy-hv,?_⟩,
    ⟨i₀+u,by linear_combination hi+hu,?_⟩,
    ⟨q+z.h*v,by linear_combination hq+z.h*hv,?_⟩⟩
  · rw [map_sub,hx',hu',innerTwo,r₀.lower];linear_combination 2*a^6*hp
  · rw [map_sub,hy',hv',hh];ring
  · rw [map_add,hi',hu',innerTwo,r₀.lower];linear_combination -4*a^6*hp
  rw [map_add,map_mul,hq',hv',h.toInitial.top];linear_combination hs

theorem Measured.left_orders (h : Measured z H 0 I Z Q w) (hn : H≠0)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a b) (he : a*(a^2+b)=0)
    (hl : z.rhoL=0 ∨ π w≠0) : LeftOrders z H Q b := by
  by_cases ha : a=0
  · subst a
    have hs := h.first_orders.axis _ r₀
    exact ⟨hs.left3,hs.left5,hs.leadJ,hs.leadQ⟩
  have hw : π w≠0 := by
    rcases hl with hv|hv
    · intro hz
      have ht := h.full.row
      rw [hv,Chart.rhoR,r₀.third,hz,mul_zero,add_zero,zero_add] at ht
      exact pow_ne_zero _ ha ht
    exact hv
  have hb := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp he).resolve_left ha)
  subst b
  exact h.left_inclined r₀ ha hn hw

end MF01.LastGate.ContactLift.Ends.Twins
