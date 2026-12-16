import NLA.MF01.TwinsDeepRight

/-! Rescale the upper error using the complete quotient. The original
right link then determines a double zero of the reduced quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


variable {L : V[X]}

lemma Chart.Layer.divide_upper (h : Chart.Layer z I Z w) (hl : I=C (z.t^2)*L) :
    ∃ α, z.a=z.t^2*α ∧ C (π α)*f.A.map π=c.B.map π*L.map π ∧ π α*π f.u=0 := by
  let K := c.B*L+C z.t*Z
  have he : C z.a*f.A=C (z.t^2)*K := by
    have hh := h.quotient
    rw [Chart.G,hl] at hh
    unfold K;simp only [map_pow] at hh ⊢
    linear_combination hh
  have hn : ∃ i, π (f.A.coeff i)≠0 := by
    by_contra! hu
    apply f.live
    ext i
    rw [coeff_map,hu,coeff_zero]
  obtain ⟨i,hi⟩ := hn
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hi).exists_right_inv
  have ha := congrArg (fun P : V[X] => P.coeff i) he
  rw [coeff_C_mul,coeff_C_mul] at ha
  let α := K.coeff i*v
  have hu : z.a=z.t^2*α := by unfold α;linear_combination v*ha-z.a*hv
  have ht := pow_ne_zero 2 z.live
  refine ⟨α,hu,?_,?_⟩
  · rw [hu,map_mul,mul_assoc] at he
    have hh := congrArg (Polynomial.map π) (mul_left_cancel₀ (C_ne_zero.mpr ht) he)
    unfold K at hh
    rwa [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_C,z.small,map_zero,zero_mul,add_zero] at hh
  have hw := h.value
  rw [Chart.v,hu,mul_assoc,show (3:ℕ)=2+1 by decide,pow_add,pow_one,mul_assoc (z.t^2) z.t w] at hw
  have hw' : α*f.u=z.t*w := mul_left_cancel₀ ht hw
  rw [← map_mul,hw',map_mul,z.small,zero_mul]

lemma Chart.Layer.double_right [CharP (ResidueField V) 13]
    (h : Chart.Layer z I Z w) (hl : I=C (z.t^2)*L) (h4 : ((z.Q.map π)^2).coeff 4=0) :
    (X-1)^6∣X^4*(X-1)^4*L.map π := by
  obtain ⟨α,ha,hm,hu⟩ := h.divide_upper hl
  have hr := multiply_condition (π α) r.upperR
  rw [mul_add,hm,f.octic,← map_mul,hu,map_zero,add_zero] at hr
  convert dvd_add ((pow_dvd_pow _ (by decide : 6≤8)).trans hr)
    (dvd_mul_of_dvd_right (Chart.deep_right ha h4) (X^16)) using 1
  ring

end MF01.LastGate.ContactLift.Ends.Twins
