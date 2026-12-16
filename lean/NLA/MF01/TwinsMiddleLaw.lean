import NLA.MF01.TwinsRightMiddle

/-! Apply the middle interpolation identity after multiplying its left
third row by the same two-by-two determinant. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


noncomputable def middleLaw {F : Type*} [Field F] (P U : F[X]) (H B u : F) :=
    let p := minor5 P U (4*B-12*u^3) (10*H)
    let q := minor7 P U (4*B-12*u^3) (10*H)
    let o := u^6-oddOffset H P U
    let m := responseDet P U
    middleThird P U H (-4) (-2*H) p q o m+m*(7*u^7)-16*m*(9*u^7-middleTwo P U H)

variable [CharP (ResidueField V) 13] {d u : ResidueField V}

theorem RegularEven.middle_law (a : RegularEven z H w b d u) (h : Measured z H 0 I Z Q w) :
    middleLaw (z.P.map π) (z.U.map π) H (7*b^3+2*b*d) u=0 := by
  obtain ⟨x,y,v,k,e⟩ := h.endpoints
  have ac := h.first_contact e
  obtain ⟨s,hs⟩ := ac.left
  have ev := a.left.even_low
  have hy := (h.values5 e).1
  rw [ev.u3,zero_mul] at hy
  obtain ⟨h2,h3⟩ := hs.weighted e.left ev z.small ((mul_eq_zero.mp hy).resolve_left two_unit13)
    z.fitP.degree z.fitP.top z.fitU.degree z.fitU.top z.stepL
    (z.exactL 9 (by decide) (by decide)) (z.exactL 11 (by decide) (by decide))
    h.left.sixth a.cofactors.five a.cofactors.seven (h.first_orders.axis u a.right).left5
  rw [(h.derivatives e).low] at h3
  obtain ⟨hr,ht⟩ := ac.axis_middle h e a.right
  obtain ⟨L,R,hj⟩ := h.middle_jets
  have hh := hj.interpolate h.full.degree z.live z.small a.delay h2 hr h3 ht
  rw [map_response_det,a.lower] at hh
  exact sub_eq_zero.mpr hh

end MF01.LastGate.ContactLift.Ends.Twins
