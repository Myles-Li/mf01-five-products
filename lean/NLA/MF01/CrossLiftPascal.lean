import NLA.MF01.CrossLiftMiddle

/-! The low half of the binomial correction has integral coefficients. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {F : Type*} [CommRing F]

noncomputable def pascal (z : F) :=
  C (z^24)*X^2-C (6*z^22)*X^4+C (22*z^20)*X^6-C (55*z^18)*X^8+
    C (99*z^16)*X^10-C (132*z^14)*X^12

lemma pascal_map {T : Type*} [CommRing T] (f : F →+* T) (z : F) :
    (pascal z).map f=pascal (f z) := by
  simp only [pascal,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,map_mul f,map_ofNat f,map_pow f]

variable {V : ValuationSubring AlgClosureReal} {z : V} {R : V[X]}

set_option maxHeartbeats 600000 in
lemma pascal_low (h : block z 13 13=X^26-C (z^26)+C 13*R) : X^13∣R-pascal z := by
  have hh : block z 13 13=expand V 2 ((X+C (-(z^2)))^13) := by
    rw [Balanced.block_eq,map_pow (expand V 2),map_add,expand_X,expand_C,map_neg,sub_eq_add_neg]
  rw [hh] at h
  rw [X_pow_dvd_iff]
  intro i hi
  have he := congrArg (fun P : V[X] => P.coeff i) h
  rw [coeff_expand (by decide : 0<2),coeff_X_add_C_pow,coeff_add,coeff_sub,
    coeff_X_pow,coeff_C,coeff_C_mul] at he
  rw [coeff_sub,sub_eq_zero]
  apply mul_left_cancel₀ (by norm_num : (13:V)≠0)
  rw [eq_sub_of_add_eq' he.symm]
  simp only [pascal,coeff_add,coeff_sub,coeff_C_mul_X_pow]
  interval_cases i <;> norm_num [Nat.choose] <;> ring

lemma pascal_mod (h : block z 13 13=X^26-C (z^26)+C 13*R) :
    X^13∣R.map (residue V)-pascal (residue V z) := by
  have he := Polynomial.map_dvd (residue V) (pascal_low h)
  rwa [Polynomial.map_pow,map_X,Polynomial.map_sub,pascal_map] at he

end MF01.LastGate.CrossLift
