import NLA.MF01.TwinsFirstOrders

/-! Divide the three exact right tails by v-u². Keep the remainder in
characteristic zero, with the factor 13 exposed before any reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
section
variable {R : Type*} [CommRing R]

noncomputable def tail7Lin (u v : R) :=
  -3120*u^7-68656*u^5*v+17360*u^3*v^2-560*u*v^3
noncomputable def tail3Lin (u v : R) := 238*u^3-42*u*v
noncomputable def tail5Lin (u v : R) :=
  -581360*u^9-581360*u^7*v+893200*u^5*v^2-110320*u^3*v^3+1680*u*v^4

set_option maxHeartbeats 1300000 in
lemma inclined_tail (u v : R) :
    let A := tail8 u v ^ 2
    A.coeff 7=tail7Lin u v*(v-u^2)+13*(-240*u^9) ∧
    -56*u^5+280*u^3*v-42*u*v^2=tail3Lin u v*(v-u^2)+13*(14*u^5) ∧
    2*A.coeff 5-6*u*A.coeff 6=tail5Lin u v*(v-u^2)+13*(-44720*u^11) := by
  simp only [sq (tail8 u v),conv_n]
  norm_num [Finset.sum_range_succ,tail8,coeff_pack,tail7Lin,tail3Lin,tail5Lin]
  exact ⟨by ring,by ring,by ring⟩
end

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {u v : V} {a : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma inclined_weights (hu : π u=2*a) (hv : π v=4*a^2) :
    π (tail7Lin u v)=11*a^7 ∧ π (-240*u^9)=9*a^9 ∧
    π (tail3Lin u v)=8*a^3 ∧ π (14*u^5)=6*a^5 ∧
    π (tail5Lin u v)=11*a^9 ∧ π (-44720*u^11)=0 := by
  have hp := Outer.thirteen (R:=ResidueField V)
  simp only [tail7Lin,tail3Lin,tail5Lin,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,hu,hv]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination -541303*a^7*hp
  · linear_combination -9453*a^9*hp
  · linear_combination 120*a^3*hp
  · linear_combination 34*a^5*hp
  · linear_combination -14893687*a^9*hp
  linear_combination -7045120*a^11*hp

lemma Chart.inclined_tail (z : Chart r) (h : HighCenter (z.Q.map π) (z.W.map π) H a (-a^2)) :
    ∃ u v : V, π u=2*a ∧ π v=4*a^2 ∧
      (z.Q^2).coeff 7=tail7Lin u v*(v-u^2)+13*(-240*u^9) ∧
      (z.W^2-z.Q).coeff 3=tail3Lin u v*(v-u^2)+13*(14*u^5) ∧
      oddResponse z.Q z.W=tail5Lin u v*(v-u^2)+13*(-44720*u^11) := by
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨e,he⟩ := h2.exists_right_inv
  let u := e^2*z.Q.coeff 7
  let v := e*z.Q.coeff 6
  have hu : z.Q.coeff 7=4*u := by
    unfold u;linear_combination -(2*e+1)*z.Q.coeff 7*he
  have hv : z.Q.coeff 6=2*v := by unfold v;linear_combination -z.Q.coeff 6*he
  have hp := tail8_unique h2.ne_zero z.fitQ.degree z.fitQ.top hu hv z.exactR
  have hs := z.stepR
  rw [hp] at hs
  obtain ⟨h3,hl⟩ := tail8_lower h2 z.fitW.degree z.fitW.top hs
  obtain ⟨e7,e3,e5⟩ := Twins.inclined_tail u v
  refine ⟨u,v,?_,?_,by rw [hp];exact e7,by rw [hp,hl];exact e3,?_⟩
  · have hh := h.roots.p7
    rw [coeff_map,hu,map_mul,map_ofNat] at hh
    have h4 : (4:ResidueField V)≠0 := by
      rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
    apply mul_left_cancel₀ h4
    linear_combination hh
  · have hh := h.roots.p6
    rw [coeff_map,hv,map_mul,map_ofNat] at hh
    apply mul_left_cancel₀ two_unit13
    linear_combination hh+a^2*(Outer.thirteen (R:=ResidueField V))
  rw [oddResponse,hp,h3]
  linear_combination e5

end MF01.LastGate.ContactLift.Ends.Twins
