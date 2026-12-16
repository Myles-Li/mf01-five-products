import NLA.MF01.TwinsUnique

/-! The right sixth row records the value of the complete quotient
after stripping its double zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] {M N : F[X]} {a : F}

lemma right_lead (hn : N=C a*((X-1)^2*(X^2+4)))
    (hm : (X-1)^6∣M) (he : (X-1)^8∣X^4*(X-1)^4*N-X^16*M) :
    (taylor 1 M).coeff 6=5*a := by
  obtain ⟨D,hD⟩ := hm
  obtain ⟨K,hK⟩ := he
  have hu : C a*X^4*(X^2+4)-X^16*D=(X-1)^2*K := by
    apply mul_left_cancel₀ (pow_ne_zero 6 (Triple.y_monic F).ne_zero)
    rw [hD,hn] at hK
    linear_combination hK
  have hs := congrArg (eval (1:F)) hu
  norm_num at hs
  rw [hD,taylor_mul,taylor_pow,map_sub,taylor_one,taylor_X,map_one,add_sub_cancel_right,
    coeff_X_pow_mul _ 6 0,taylor_coeff_zero]
  linear_combination -hs

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}

variable [CharP (ResidueField V) 13]

lemma Single.right_lead (a : Single z j I w x L) (h : UniqueCase z H j I Z Q w)
    (hj : j≠0) :
    ∃ M : V[X], taylor 1 (C z.a*r.upper.D)=C (z.t^2)*M ∧ π (M.coeff 6)=7*x^12 := by
  obtain ⟨α,ha,hm,hu⟩ := h.full.divide_upper a.data.divide
  have hr := multiply_condition (π α) r.upperR
  rw [mul_add,hm,f.octic,← map_mul,hu,map_zero,add_zero] at hr
  have hl : L.map π=C (4*x^12)*((X-1)^2*(X^2+4)) := by
    rw [a.data.leading,a.leftFourth]
    have hp := congrArg (C : ResidueField V →+* (ResidueField V)[X])
      (Outer.thirteen (R:=ResidueField V))
    simp only [map_ofNat,map_mul,map_pow,map_zero] at hp ⊢
    linear_combination (C x)^12*(X-1)*hp
  have hd := Chart.deep_right ha (h.cases ((mul_eq_zero.mp h.separate).resolve_right hj)).1
  have he := Twins.right_lead hl hd hr
  refine ⟨taylor 1 (C α*r.upper.D),?_,?_⟩
  · rw [ha,map_mul C,mul_assoc,taylor_mul,taylor_C]
  rw [← coeff_map,map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C,he]
  linear_combination x^12*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
