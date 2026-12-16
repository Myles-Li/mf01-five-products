import NLA.MF01.TwinsLeadTest

/-! A common divisor of 13 and the scale. Both shifted fifth entries
are pure characteristic corrections and detect an inclined right end. -/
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

lemma Measured.shifted_orders (h : Measured z H 0 I Z Q w)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) (ha : a≠0)
    (ht : z.t=δ*k) (hd : (13:V)=δ*d) (e : OuterReadings z H Q l) :
    AtOrder δ (tilt l (shiftRow (project c.B z.J)) .fifth) (3*a^5*π d) ∧
    AtOrder δ (tilt l (shiftRow (project c.B Q)) .fifth) (-9*H*a^11*π d) := by
  obtain ⟨⟨b,hb,hb'⟩,⟨p,hp,hp'⟩⟩ := h.toInitial.inclined_orders r₀ ha ht hd
  obtain ⟨x,hx,hx'⟩ := e.low.change ht
  obtain ⟨y,hy,hy'⟩ := e.high.change ht
  obtain ⟨u,hu,hu'⟩ := h.toInitial.lead.change ht
  obtain ⟨v,hv,hv'⟩ := h.square_lead.change ht
  have hs := r₀.inclined_shifts.2
  rw [shift_fifth l z.degreeJ,shift_fifth l h.square_degree]
  constructor
  · refine ⟨x+u+b,by linear_combination hx+hu+hb,?_⟩
    rw [map_add,map_add,hx',hu',hb',innerTwo,r₀.lower]
    linear_combination -4*a^6*π k*(Outer.thirteen (R:=ResidueField V))
  refine ⟨y+v+z.h*p,by linear_combination hy+hv+z.h*hp,?_⟩
  rw [map_add,map_add,map_mul,hy',hv',h.toInitial.top,hp']
  linear_combination π k*hs

lemma Measured.characteristic_zero (h : Measured z H 0 I Z Q w)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) (ha : a≠0)
    (hn : H≠0) (hw : π w≠0) (ht : z.t=δ*k) (hd : (13:V)=δ*d) : π d=0 := by
  obtain ⟨l,m,T,hb⟩ := z.basis
  have e := h.outer_readings hb
  obtain ⟨hh,hq⟩ := h.shifted_orders r₀ ha ht hd e
  have hδ : δ≠0 := fun he => z.live (by rw [ht,he,zero_mul])
  have h13 : π (13:V)=0 := by rw [map_ofNat];exact Outer.thirteen
  rw [hd,map_mul] at h13
  by_contra hd'
  have hs := (mul_eq_zero.mp h13).resolve_right hd'
  have ht' : δ^2∣z.t^2 := ⟨k^2,by rw [ht,mul_pow]⟩
  have hu := h.common.shiftRow.transverse_test hδ hs hh
    (by rw [shift_transverse];exact ht'.trans e.lower) hq
    (by rw [shift_transverse];exact ht'.trans e.upper)
  rw [shift_transverse,h.full.middle_transverse (hb.linear_zero (z:=z)).1] at hu
  rcases hu with he|he|he
  · exact mul_ne_zero (mul_ne_zero three_live (pow_ne_zero _ ha)) hd' he
  · have h9 : (9:ResidueField V)≠0 := by
      rw [show (9:ResidueField V)=3^2 by norm_num];exact pow_ne_zero _ three_live
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h9) hn)
      (pow_ne_zero _ ha)) hd' he
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  exact mul_ne_zero h4 hw he

theorem Measured.characteristic_late (h : Measured z H 0 I Z Q w)
    (r₀ : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) (ha : a≠0)
    (hn : H≠0) (hw : π w≠0) : AtOrder z.t (13:V) 0 := by
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      z.t (13:V) with ⟨d,hd⟩|⟨k,hk⟩
  · exact ⟨d,hd,h.characteristic_zero r₀ ha hn hw (mul_one _).symm hd⟩
  have he := h.characteristic_zero r₀ ha hn hw hk (mul_one _).symm
  exact (one_ne_zero ((map_one π).symm.trans he)).elim

end MF01.LastGate.ContactLift.Ends.Twins
