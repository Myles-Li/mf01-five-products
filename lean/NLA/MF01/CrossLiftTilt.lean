import NLA.MF01.CrossLiftFourth

open Polynomial
namespace MF01.LastGate.CrossLift

variable {F : Type*} [Field F] [CharP F 13]

noncomputable def lin7 (u : F) : F[X] := C 7*(X+C u)+X
noncomputable def reduced (u : F) (L : F[X]) :=
  (X^2+C u*X)*derivative L-(C 3*X+C u)*L

omit [CharP F 13] in
lemma root_deriv (u : F) : derivative (X^7*(X+C u))=X^6*lin7 u := by
  rw [derivative_mul,derivative_X_pow,map_add,derivative_C,derivative_X,lin7,Nat.cast_ofNat]
  ring

lemma br7 (u : F) (L : F[X]) :
    br 2 (X^7*(X+C u)) L=X^6*reduced u L := by
  rw [br,root_deriv,reduced,lin7,map_ofNat,map_ofNat,map_ofNat]
  have hz := congrArg C (zero13 (F:=F))
  rw [map_ofNat,map_zero] at hz
  linear_combination -X^6*(X+C u)*L*hz

lemma residual_tilt (u t : F) (L : F[X]) :
    C 2*(X^14*(X+C u)^2)*br 2 (X^7*(X+C u)) L-
      C (4*t)*(X^13*derivative (X^7*(X+C u)))=
      X^19*(X*(C 2*((X+C u)^2*reduced u L))-C (4*t)*lin7 u) := by
  rw [br7,root_deriv]
  ring

omit [CharP F 13] in
lemma cancel_low {P Q : F[X]} {k : ℕ} (hc : P.coeff 0≠0)
    (h : ∀ i, i<k → (P*Q).coeff i=0) : ∀ i, i<k → Q.coeff i=0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := h i hi
    rw [mul_comm,Band.conv,Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj => by
        have := Finset.mem_range.mp hj
        rw [ih j this (by omega),zero_mul]),zero_add,Nat.sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hc

lemma tilt_low {u t : F} {L : F[X]} (hu : u≠0)
    (h : ∀ i, 14≤ i → i<26 →
      (C 2*(X^14*(X+C u)^2)*br 2 (X^7*(X+C u)) L-
        C (4*t)*(X^13*derivative (X^7*(X+C u)))).coeff i=0) :
    t=0 ∧ ∀ i, i<6 → (reduced u L).coeff i=0 := by
  have he (i : ℕ) (hi : i<7) :
      (X*(C 2*((X+C u)^2*reduced u L))-C (4*t)*lin7 u).coeff i=0 := by
    have hh := h (i+19) (by omega) (by omega)
    rwa [residual_tilt,coeff_X_pow_mul] at hh
  have ht : t=0 := by
    have hh := he 0 (by decide)
    rw [coeff_sub,coeff_X_mul_zero,coeff_C_mul,lin7,coeff_add,coeff_C_mul,coeff_add,
      coeff_X_zero,coeff_C_zero,zero_add,add_zero,zero_sub,neg_eq_zero] at hh
    have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero 2 two_unit13
    have h7 : (7:F)≠0 := by exact_mod_cast (show ((7:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero h7 hu))).resolve_left h4
  refine ⟨ht,cancel_low (P:=(X+C u)^2) ?_ ?_⟩
  · rw [coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add]
    exact pow_ne_zero 2 hu
  intro i hi
  have hx := he (i+1) (by omega)
  rw [ht,mul_zero,map_zero,zero_mul,sub_zero,coeff_X_mul,coeff_C_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left two_unit13

end MF01.LastGate.CrossLift
