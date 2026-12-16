import NLA.MF01.JetSymmetricCoeff19

open Polynomial
namespace MF01.Hermite19.Jets

variable {F : Type*} [Field F] [CharP F 19]

lemma regular_axial : SymmetricRegular (1+X^4:F[X]) 17 4 := by
  intro u g du hu hj h9 h
  have h18 := h 18 (by decide) (by decide)
  have h19 := h 19 (by decide) (by decide)
  rw [quartic_at _ du hu 5] at h9
  rw [with_error,quartic_at _ du hu 14] at h18
  rw [with_error,quartic_at _ du hu 15] at h19
  have h6 : (6:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 6 (by decide)
  have h126 : (126:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 126 (by decide)
  norm_num [axial_coeff,Nat.choose,h6,h126] at h9 h18 h19
  rw [quartic_tangent du hu,h9,h18,h19,hj]
  simp

namespace Cubic

set_option maxHeartbeats 800000 in
lemma det {s : F} (hs : equation s=0) :
    (1+12*s+6*s^2)*(36+504*s+1260*s^2+504*s^3)-
      (4+12*s)*(9+252*s+1260*s^2+1260*s^3+126*s^4)≠0 := by
  intro h
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  unfold equation at hs
  apply one_ne_zero (α:=F)
  linear_combination (2*s^2-9)*h+(-8*s^4-5*s^3-2*s^2-s-8)*hs-
    (-784*s^7+1792*s^6-1176*s^5+676*s^4-155*s^3+2714*s^2-1563*s+301)*hp

lemma nonzero7 {s : F} (hs : equation s=0) : 36+504*s+1260*s^2+504*s^3≠0 := by
  intro he
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  unfold equation at hs
  apply one_ne_zero (α:=F)
  linear_combination (8*s^2+2*s+15)*he+(2*s^2+11*s+18)*hs-
    (448*s^5+1232*s^4-280*s^3-2530*s^2+3781*s-649)*hp

lemma regular_symmetric {s : F} (hs : equation s=0) :
    SymmetricRegular (1+X^2+C s*X^4) 19 2 := by
  intro u g du hu hj h9 h
  have h17 := h 17 (by decide) (by decide)
  have h18 := h 18 (by decide) (by decide)
  rw [quartic_at _ du hu 5] at h9
  rw [with_error,quartic_at _ du hu 13] at h17
  rw [with_error,quartic_at _ du hu 14] at h18
  norm_num [symmetric_coeff,hj] at h9 h17 h18
  rw [lower4,lower3] at h9
  rw [eighth,seventh] at h17
  have h1 : u.coeff 1=0 := by
    apply mul_right_cancel₀ (det hs)
    linear_combination (36+504*s+1260*s^2+504*s^3)*h9-(4+12*s)*h17
  have h3 : u.coeff 3=0 := by
    apply mul_right_cancel₀ (nonzero7 hs)
    rw [h1,zero_mul,zero_add] at h17
    rw [h17,zero_mul]
  have h4 : u.coeff 4=0 := by
    exact h18.resolve_right (by rw [seventh];exact nonzero7 hs)
  rw [quartic_tangent du hu,h1,hj,h3,h4]
  simp

end Cubic
end MF01.Hermite19.Jets
