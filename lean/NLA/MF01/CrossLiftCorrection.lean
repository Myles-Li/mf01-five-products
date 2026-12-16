import NLA.MF01.CrossLiftBands

/-! The upper even binomial terms and the three odd primitive terms.
    In the latter the factor z^12 has already been absorbed into γ. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {F : Type*} [CommRing F]

noncomputable def entire (z : F) : F[X] :=
  pascal z+C (132*z^12)*X^14-C (99*z^10)*X^16+C (55*z^8)*X^18-
    C (22*z^6)*X^20+C (6*z^4)*X^22-C (z^2)*X^24

noncomputable def tail (z : F) : F[X] :=
  C (2*z^6)*X^7+C (3*z^4)*X^9+C (6*z^2)*X^11

lemma entire_map {T : Type*} [CommRing T] (φ : F →+* T) (z : F) :
    (entire z).map φ=entire (φ z) := by
  simp only [entire,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,pascal_map,map_C,map_mul φ,map_ofNat φ,map_pow φ]

variable {V : ValuationSubring AlgClosureReal} {z : V} {R A : V[X]}
local notation "ρ" => Thick.red V

set_option maxHeartbeats 1600000 in
lemma entire_exact (h : block z 13 13=X^26-C (z^26)+C 13*R) : R=entire z := by
  have hh : block z 13 13=expand V 2 ((X+C (-(z^2)))^13) := by
    rw [Balanced.block_eq,map_pow (expand V 2),map_add,expand_X,expand_C,map_neg,sub_eq_add_neg]
  have hd : (C 13*R).natDegree≤26 := by
    rw [eq_sub_of_add_eq' h.symm]
    exact (natDegree_sub_le _ _).trans (max_le (block_deg _ _ _).le
      (by rw [natDegree_sub_C,natDegree_X_pow]))
  rw [natDegree_C_mul (by norm_num : (13:V)≠0)] at hd
  have hd' : (entire z).natDegree≤26 := by unfold entire pascal;compute_degree;decide
  ext i : 1
  by_cases hi : 26 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hi)]
  rw [hh] at h
  have he := congrArg (fun P : V[X] => P.coeff i) h
  rw [coeff_expand (by decide : 0<2),coeff_X_add_C_pow,coeff_add,coeff_sub,
    coeff_X_pow,coeff_C,coeff_C_mul] at he
  apply mul_left_cancel₀ (by norm_num : (13:V)≠0)
  rw [eq_sub_of_add_eq' he.symm]
  simp only [entire,pascal,coeff_add,coeff_sub,coeff_C_mul_X_pow]
  have : i≤26 := by omega
  interval_cases i <;> norm_num [Nat.choose] <;> ring

variable [CharP (ResidueField V) 13]

lemma primitive_derivative (h : Balanced.H z=C (z^12)*X^13+C 13*A) :
    derivative A=block z 12 12-C (z^12)*X^12 := by
  have hd := Balanced.H_deriv z
  rw [h,map_add,derivative_C_mul,derivative_X_pow,derivative_C_mul,Nat.cast_ofNat] at hd
  apply mul_left_cancel₀ (show C (13:V)≠0 from C_ne_zero.mpr (by norm_num))
  norm_num only [Nat.reduceSub,map_ofNat] at hd ⊢
  linear_combination hd

end MF01.LastGate.CrossLift
