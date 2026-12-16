import NLA.MF01.LastStatic

/-! Recover the quotient from low powers of U, the differential
polynomial, and one integration constant at position seven. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

lemma integral_eq {U Z W Q : F[X]} (he : W*Q=driving U Z) :
    W*Q*U^11=6*(Z*U^12)+derivative (Z*U^12)*X := by
  have hz : (13:F[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
  rw [he,driving,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat,show 12-1=11 by decide]
  linear_combination -derivative U*Z*U^11*X*hz

lemma integral_read {U Z W Q : F[X]} (he : W*Q=driving U Z) (i : ℕ) :
    (W*Q*U^11).coeff i=(6+i:F)*(Z*U^12).coeff i := by
  rw [integral_eq he,coeff_add,← map_ofNat C 6,coeff_C_mul]
  cases i with
  | zero => rw [coeff_mul_X_zero,add_zero,Nat.cast_zero,add_zero]
  | succ i =>
    rw [coeff_mul_X,coeff_derivative,Nat.cast_succ]
    ring

lemma unit_thirteen {U : F[X]} (h : U.coeff 0=1) : X^13∣U^13-1 := by
  obtain ⟨R,hr⟩ := frob_start h
  refine ⟨C ((U.coeff 1)^13)+X^13*R,?_⟩
  linear_combination hr

namespace Core

noncomputable def prefixZ (r : Core F a b) := C r.θ+r.gap*X

lemma small_root (r : Core F a b) : X^13∣reflect 16 r.S-r.top^7 := by
  obtain ⟨R,hr⟩ := r.rootS
  refine ⟨X^7*R-r.top^7*C (halfLift r.top r.d)+C (r.θ/2)*X^6,?_⟩
  unfold approxS at hr
  linear_combination hr

lemma low_product (r : Core F a b) (Q : F[X]) :
    X^13∣(reflect 16 r.S)*Q*r.top^11-Q*r.top^5 := by
  obtain ⟨R,hr⟩ := r.small_root
  obtain ⟨V,hv⟩ := unit_thirteen r.top_const
  refine ⟨R*Q*r.top^11+V*Q*r.top^5,?_⟩
  linear_combination Q*r.top^11*hr+Q*r.top^5*hv

lemma driver_coeff (r : Core F a b) {Q : F[X]}
    (he : reflect 16 r.S*Q=driving r.top r.prefixZ) {i : ℕ} (hi : i<13) :
    (Q*r.top^5).coeff i=(6+i:F)*(r.prefixZ*r.top^12).coeff i := by
  rw [← coeff_dvd_sub (r.low_product Q) hi,integral_read he]

lemma read_H (r : Core F a b) {i : ℕ} (hi : i<12) :
    (r.prefixZ*r.top^12*r.top^4).coeff (i+1)=
      r.θ*(r.top^3).coeff (i+1)+r.divG.coeff i := by
  have hd : X^13∣r.prefixZ*r.top^12*r.top^4-r.prefixZ*r.top^3 := by
    obtain ⟨R,hr⟩ := unit_thirteen r.top_const
    refine ⟨r.prefixZ*r.top^3*R,?_⟩
    linear_combination r.prefixZ*r.top^3*hr
  rw [coeff_dvd_sub hd (by omega : i+1<13),prefixZ,add_mul,
    mul_right_comm r.gap X,coeff_add,coeff_mul_X,coeff_C_mul]
  rfl

end Core
end MF01.LastGate
