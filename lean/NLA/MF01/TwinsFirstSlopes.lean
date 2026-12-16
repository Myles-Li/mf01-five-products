import NLA.MF01.TwinsFirstContact

/-! Determine the quadratic and cubic coefficients of the quotient in
both coordinates. The sum of the first derivatives is fixed by its head. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v : V}

structure Derivatives (z : Chart r) (H : ResidueField V) (I : V[X]) (x y u v : V) : Prop where
  left : AtOrder z.t (I.coeff 2-z.h) (-2*π y-π v)
  right : AtOrder z.t ((taylor 1 I).coeff 2-z.h) (π y+2*π v)
  low : π (I.coeff 3)= -2*H
  high : π ((taylor 1 I).coeff 3)=2*H
  together : AtOrder z.t (2*(y+v)-(z.U.coeff 3+z.W.coeff 3)*z.h) (4*(π u-π x))

lemma Measured.derivatives (h : Measured z H j I Z Q w) (e : Both z H I x y u v) :
    Derivatives z H I x y u v := by
  obtain ⟨ha,hb,hc⟩ := quartic_extra h.full.cap
  have hd := quartic_slope_sum h.full.cap
  rw [h.full.head.1] at ha
  rw [h.full.head.1,e.left.constant,e.left.linear,e.right.constant,e.right.linear] at hb hc hd
  have hi := congrArg π hd
  simp only [map_mul,map_pow,map_ofNat,map_sub,map_add,z.small,h.toInitial.top,
    zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hi
  obtain ⟨_,_,a,_,_,hh⟩ := h.full.exact_slopes e
  refine ⟨⟨3*z.t*(u-x)-2*y-v,by linear_combination hb,?_⟩,
    ⟨y+2*v-3*z.t*(u-x),by linear_combination hc,?_⟩,
    by linear_combination -hi,?_,⟨4*(u-x)+z.t^3*a,by linear_combination hh,?_⟩⟩
  · simp only [map_sub,map_mul,map_ofNat,z.small];ring
  · simp only [map_sub,map_add,map_mul,map_ofNat,z.small];ring
  · rw [ha,map_add,map_mul,map_ofNat,h.toInitial.top]
    linear_combination -hi
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,z.small];ring

lemma Measured.values5 (h : Measured z H j I Z Q w) (e : Both z H I x y u v) :
    2*π y=(z.U.map π).coeff 3*H ∧ 2*π v=(z.W.map π).coeff 3*H := by
  have hl := h.highL
  have hr := h.highR
  rw [Chart.l,← coeff_map,Polynomial.map_pow,e.left.fifth] at hl
  rw [Chart.q,← coeff_map,Polynomial.map_pow,e.right.fifth] at hr
  exact ⟨by linear_combination hl,by linear_combination hr⟩

lemma FirstContact.responses (a : FirstContact z I Z Q w x y u v)
    (h : Measured z H j I Z Q w) (e : Both z H I x y u v) :
    AtOrder z.t (oddResponse z.P z.U-(2*y-z.U.coeff 3*I.coeff 2))
      (fifthDrift (z.P.map π) (z.U.map π) (-4) (-2*H)) ∧
    AtOrder z.t (oddResponse z.Q z.W-(2*v-z.W.coeff 3*(taylor 1 I).coeff 2))
      (fifthDrift (z.Q.map π) (z.W.map π) 4 (2*H)) := by
  have hl := h.highL
  have hr := h.highR
  rw [Chart.l,← coeff_map,Polynomial.map_pow] at hl
  rw [Chart.q,← coeff_map,Polynomial.map_pow] at hr
  obtain ⟨_,ha⟩ := a.left
  have hs := h.derivatives e
  constructor
  · have he := ha.odd e.left z.small z.fitU.degree z.fitU.top h.left.sixth hl
    rwa [hs.low] at he
  have he := a.right.odd e.right z.small z.fitW.degree z.fitW.top h.right.sixth hr
  rwa [hs.high] at he

end MF01.LastGate.ContactLift.Ends.Twins
