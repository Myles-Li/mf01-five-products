import NLA.MF01.TwinsJointScale

/-! Scale the original links before passing to the residue field.
Keep both the quotient and the two unshifted upper errors. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {μ u k b α : V} {L M N : V[X]}


lemma JointScale.divide (s : JointScale z I μ u k b L) (h : Chart.Layer z I Z w) :
    ∃ α, z.a=μ*α ∧ C (π α)*f.A.map π=c.B.map π*L.map π ∧ π α*π f.u=0 := by
  let K := c.B*L+C z.t*(C u*Z)
  have he : C z.a*f.A=C μ*K := by
    have hh := h.quotient
    rw [Chart.G,s.full,show (3:ℕ)=2+1 by decide,pow_succ,s.square] at hh
    unfold K;simp only [map_mul] at hh ⊢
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
  have hu : z.a=μ*α := by unfold α;linear_combination v*ha-z.a*hv
  refine ⟨α,hu,?_,?_⟩
  · rw [hu,map_mul,mul_assoc] at he
    have hh := congrArg (Polynomial.map π) (mul_left_cancel₀ (C_ne_zero.mpr s.live) he)
    unfold K at hh
    rwa [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_C,z.small,map_zero,zero_mul,add_zero] at hh
  have hw := h.value
  rw [Chart.v,hu,mul_assoc,show (3:ℕ)=2+1 by decide,pow_succ,s.square,
    mul_assoc μ u z.t,mul_assoc μ] at hw
  have hw' : α*f.u=u*z.t*w := mul_left_cancel₀ s.live hw
  rw [← map_mul,hw',map_mul,map_mul,z.small,mul_zero,zero_mul]

lemma JointScale.links [CharP (ResidueField V) 13] (s : JointScale z I μ u k b L)
    (h : Chart.Layer z I Z w) :
    ∃ α, z.a=μ*α ∧
    X^8∣(1-X)*X^4*L.map π-C (π α)*r.upper.T.map π ∧
    (X-1)^8∣X*(X-1)^4*L.map π-C (π α)*r.upper.D.map π := by
  obtain ⟨α,ha,hm,hu⟩ := s.divide h
  have hl := multiply_condition (π α) r.upperL
  have hr := multiply_condition (π α) r.upperR
  rw [hm,f.octic] at hl
  rw [mul_add,hm,f.octic,← map_mul,hu,map_zero,add_zero] at hr
  exact ⟨α,ha,shorten_left hl,shorten_right hr⟩

end MF01.LastGate.ContactLift.Ends.Twins
