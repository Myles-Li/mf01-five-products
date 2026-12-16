import NLA.MF01.TwinsTailWeights

/-! An exact relation on the right with two coefficients vanishing
in the residue field. This holds across all secondary scales. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


def FifthLaw (z : Chart r) : Prop :=
  ∃ c d : V, π c=0 ∧ π d=0 ∧
    2*(z.Q^2).coeff 5-3*z.W.coeff 3*(z.Q^2).coeff 6=
      c*(z.W^2-z.Q).coeff 3+d*(z.Q^2).coeff 7

theorem Chart.fifth_law [CharP (ResidueField V) 13] (z : Chart r)
    (hq : z.Q.map π=X^8) : FifthLaw z := by
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨e,he⟩ := h2.exists_right_inv
  let u := e^2*z.Q.coeff 7
  let v := e*z.Q.coeff 6
  have hu : z.Q.coeff 7=4*u := by
    unfold u;linear_combination -(2*e+1)*z.Q.coeff 7*he
  have hv : z.Q.coeff 6=2*v := by unfold v;linear_combination -z.Q.coeff 6*he
  have h0 : π u=0 := by
    unfold u;rw [map_mul,← coeff_map,hq,coeff_X_pow,if_neg (by decide),mul_zero]
  have h1 : π v=0 := by
    unfold v;rw [map_mul,← coeff_map,hq,coeff_X_pow,if_neg (by decide),mul_zero]
  have hp := tail8_unique h2.ne_zero z.fitQ.degree z.fitQ.top hu hv z.exactR
  have hs := z.stepR
  rw [hp] at hs
  obtain ⟨h3,hl⟩ := tail8_lower h2 z.fitW.degree z.fitW.top hs
  have hN : IsUnit (59719:V) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    exact_mod_cast (show ((59719:ℕ):ResidueField V)≠0 from fun hz =>
      (by decide : ¬13∣59719) ((CharP.cast_eq_zero_iff _ 13 59719).mp hz))
  obtain ⟨w,hw⟩ := hN.exists_right_inv
  refine ⟨w*weight6 u v,w*weight2 u v,?_,?_,?_⟩
  · simp only [weight6,map_mul,map_pow,map_sub,map_add,h0,h1];ring
  · simp only [weight2,map_mul,map_pow,map_add,h0,h1];ring
  rw [hp,h3,hl]
  apply hN.mul_right_inj.mp
  rw [tail8_identity]
  linear_combination -(weight6 u v*(-56*u^5+280*u^3*v-42*u*v^2)+
    weight2 u v*(tail8 u v^2).coeff 7)*hw

end MF01.LastGate.ContactLift.Ends.Twins
