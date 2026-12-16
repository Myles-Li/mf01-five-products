import NLA.MF01.CrossLiftTriangle

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13] {D P : F[X]} {j : F}

noncomputable def direct (a b : F) := C b*X^11-C (2*a)*X^12

namespace Triangle
variable (h : Triangle D P j)
include h

lemma top :
    9*D.coeff 1*P.coeff 11=24*j ∧ 10*D.coeff 1*P.coeff 12+7*D.coeff 2*P.coeff 11=0 := by
  have he := h.recur 8 (by decide)
  have hf := h.recur 9 (by decide)
  norm_num [coeff_derivative,coeff_C_mul_X_pow,h.low 9 (by decide),h.low 10 (by decide)] at he hf
  exact ⟨by linear_combination he,by linear_combination hf⟩

omit h in
lemma nine : (9:F)≠0 := by
  exact_mod_cast (show ((9:ℕ):F)≠0 from fun hz =>
    (by decide : ¬13∣9) ((CharP.cast_eq_zero_iff F 13 _).mp hz))

lemma column : ∃ x : F, P=C x*direct (D.coeff 2) (D.coeff 1) ∧ (x=0 ↔ j=0) := by
  obtain ⟨he,hf⟩ := h.top
  let x := P.coeff 11/D.coeff 1
  have hx : P.coeff 11=x*D.coeff 1 := (div_mul_cancel₀ _ h.bn).symm
  rw [hx] at he hf
  have h10 : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
  have hz : P.coeff 12= -(x*(2*D.coeff 2)) := by
    apply mul_left_cancel₀ (mul_ne_zero h10 h.bn)
    linear_combination hf+x*D.coeff 1*D.coeff 2*(zero13 (F:=F))
  refine ⟨x,?_,?_⟩
  · ext i
    rw [direct,coeff_C_mul,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hi : i<11
    · rw [h.low _ hi,if_neg (by omega),if_neg (by omega),sub_zero,mul_zero]
    by_cases hi' : 12 < i
    · rw [coeff_eq_zero_of_natDegree_lt (h.degP.trans_lt hi'),
        if_neg (by omega),if_neg (by omega),sub_zero,mul_zero]
    have : i=11 ∨ i=12 := by omega
    rcases this with rfl|rfl <;> norm_num [hx,hz]
  have h24 : (24:F)≠0 := by
    exact_mod_cast (show ((24:ℕ):F)≠0 from fun he =>
      (by decide : ¬13∣24) ((CharP.cast_eq_zero_iff F 13 _).mp he))
  constructor
  · intro hu
    rw [hu,zero_mul,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h24
  intro hu
  rw [hu,mul_zero] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero nine h.bn))).resolve_right h.bn

end Triangle
end MF01.LastGate.CrossLift
