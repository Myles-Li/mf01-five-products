import NLA.MF01.LastReverse13

/-! A truncated square root in characteristic 13. No root extraction
in the coefficient field is required. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

lemma two_unit13 : (2:F)≠0 := by
  exact_mod_cast (show ((2:ℕ):F)≠0 from fun h =>
    (by decide : ¬13∣2) ((CharP.cast_eq_zero_iff _ 13 _).mp h))

lemma dbl_C (v : F) : 2*C (v/2)=C v := by
  rw [← map_ofNat C 2,← map_mul, mul_div_cancel₀ _ two_unit13]

noncomputable def halfLift (U : F[X]) (d : F) : F :=
  ((U.coeff 1)^13+d^13)/2

noncomputable def approxS (U : F[X]) (d θ : F) :=
  U^7*(1-C (halfLift U d)*X^13)+C (θ/2)*X^19

lemma sq13 {U : F[X]} (hu : U.coeff 0=1) (d : F) :
    X^26 ∣ (U^7*(1-C (halfLift U d)*X^13))^2-(1-C (d^13)*X^13)*U := by
  obtain ⟨R,hr⟩ := frob_start hu
  let a := C ((U.coeff 1)^13)
  let b := C (halfLift U d)
  have he : C (d^13)=2*b-a := by
    unfold b a halfLift
    rw [dbl_C,map_add,add_sub_cancel_left]
  refine ⟨U*(R*(1-b*X^13)^2+b^2-2*a*b+a*b^2*X^13),?_⟩
  rw [mul_pow,← pow_mul,show 7*2=13+1 by decide,pow_succ,hr,he]
  change ((1+a*X^13+X^26*R)*U)*(1-b*X^13)^2-(1-(2*b-a)*X^13)*U=_
  ring

omit [CharP F 13] in
lemma approx_const {U : F[X]} (hu : U.coeff 0=1) (d θ : F) :
    (approxS U d θ).coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero] at hu ⊢
  simp [approxS,hu]

lemma sq20 {U : F[X]} (hu : U.coeff 0=1) (d θ : F) :
    X^20∣ (approxS U d θ)^2-((1-C (d^13)*X^13)*U+C θ*X^19) := by
  let A := U^7*(1-C (halfLift U d)*X^13)
  have h : X∣A-1 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    rw [coeff_zero_eq_eval_zero] at hu
    simp [A,hu]
  obtain ⟨Q,hq⟩ := h
  have h26 : X^20∣A^2-(1-C (d^13)*X^13)*U :=
    (pow_dvd_pow _ (by decide : 20≤26)).trans (sq13 hu d)
  obtain ⟨R,hr⟩ := h26
  refine ⟨R+2*C (θ/2)*Q+C (θ/2)^2*X^18,?_⟩
  change (A+C (θ/2)*X^19)^2-_=_
  rw [← dbl_C θ]
  linear_combination hr+2*C (θ/2)*X^19*hq

end MF01.LastGate
