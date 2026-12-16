import NLA.MF01.TwinsSignal

/-! Two low rows of the quotient by the right octic. They recover
the size of the quadratic coefficient still invisible in the residue
field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


section
variable {P U : R[X]} {a b : R}

noncomputable def pulse (P : R[X]) (a b : R) :=
  2*derivative P*X*quadBase a b-P*(14*quadBase a b+derivative (quadBase a b)*X)

lemma defect_exact (he : P^2=X^14*quadBase a b+U) :
    defect a b U=P*pulse P a b := by
  let D := quadBase a b
  have hu : U=P^2-X^14*D := by unfold D;linear_combination -he
  rw [hu]
  change derivative (P^2-X^14*D)*X*D-(P^2-X^14*D)*(14*D+derivative D*X)=
    P*(2*derivative P*X*D-P*(14*D+derivative D*X))
  simp only [map_sub,derivative_mul,derivative_pow,derivative_X,Nat.cast_ofNat,Nat.reduceSub,map_ofNat]
  ring

lemma pulse_low (P : R[X]) (a b : R) :
    (pulse P a b).coeff 0= -14*b*P.coeff 0 ∧
    (pulse P a b).coeff 1= -15*a*P.coeff 0-12*b*P.coeff 1 := by
  have hd : derivative (quadBase a b)*X=2*X^2+C a*X := by
    simp only [quadBase,map_add,derivative_mul,derivative_pow,derivative_X,
      derivative_C,Nat.cast_ofNat,Nat.reduceSub,map_ofNat];ring
  have he : pulse P a b=X*(X*(2*derivative P*X-16*P)+
      C a*(C 2*(derivative P*X)-C 15*P))+C b*(C 2*(derivative P*X)-C 14*P) := by
    rw [pulse,hd,quadBase]
    simp only [map_ofNat];ring
  rw [he]
  simp only [coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,coeff_sub,
    coeff_mul_X_zero,coeff_mul_X,coeff_derivative,Nat.cast_zero]
  norm_num
  constructor <;> ring

end
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

variable {P U N : V[X]} {t a b u v y z η : V} {x : ResidueField V}

lemma Signal.pulse (s : Signal t P x a b U N u v y z η) (ht : t≠0) (hm : P.Monic) :
    ∃ W : V[X], Twins.pulse P a b=C (t^2)*W ∧ W.map π=C (-10*π u) := by
  have he := (defect_exact s.exact_sq).symm.trans s.exact_defect
  obtain ⟨W,hW⟩ := cancel_scalar (pow_ne_zero _ ht) hm
    (show P∣C (t^2)*N from ⟨_,he.symm⟩)
  have hh := s.top
  rw [hW,Polynomial.map_mul] at hh
  refine ⟨W,?_,mul_left_cancel₀ (hm.map π).ne_zero hh⟩
  apply mul_left_cancel₀ hm.ne_zero
  rw [he,hW,mul_left_comm]

end MF01.LastGate.ContactLift.Ends.Twins
