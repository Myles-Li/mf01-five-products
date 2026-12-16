import NLA.MF01.JetErrors19

open Polynomial
namespace MF01.JetRadix

variable {R : Type*} [CommRing R] (u z a b : R) (m : R[X])

lemma comp_coeff (i : ℕ) : (m.comp (C u*X)).coeff i=m.coeff i*u^i := by
  conv_lhs => rw [m.as_sum_range_C_mul_X_pow,sum_comp]
  rw [finsetSum_coeff]
  simp only [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow C,← mul_assoc,← map_mul C,
    coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  rename_i hi
  rw [Finset.mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

lemma comp_degree {n : ℕ} (h : m.natDegree ≤ n) : (m.comp (C u*X)).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [comp_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),zero_mul]

lemma comp_fixed : (fixedPoly z a).comp (C u*X)=fixedPoly (z*u) (a*u^5) := by
  rw [fixedPoly,fixedPoly,sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow C,
    ← mul_assoc,← map_mul C,show z^i*a*(Axial.fixed.getD i 0:R)*u^(i+5) =
      (z*u)^i*(a*u^5)*(Axial.fixed.getD i 0:R) by rw [mul_pow,pow_add];ring]

lemma comp_original : (original z a b m).comp (C u*X) =
    original (z*u) (a*u^5) (b*u^13) (m.comp (C u*X)) := by
  rw [original,original,add_comp,mul_comp,pow_comp,add_comp,one_comp,mul_comp,C_comp,
    X_comp,add_comp,comp_fixed,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow C,
    ← mul_assoc,← map_mul C,← mul_assoc,← map_mul C]
  rw [show -(2*z)*u = -(2*(z*u)) by ring]

variable {P S B L : R[X]}
lemma Rows.rescale (h : Rows 1 P S B L 0 0 0) :
    Rows 1 (P.comp (C u*X)) (S.comp (C u*X)) (B.comp (C u*X))
      (L.comp (C u*X)*C (u^20)) 0 0 0 := by
  refine ⟨by rw [comp_coeff,h.s0,pow_zero,one_mul],by rw [comp_coeff,h.b0,pow_zero,one_mul],
    comp_degree _ _ h.degS,comp_degree _ _ h.degB,?_,?_,?_,?_⟩
  · intro i hi
    have hh := h.sq i hi
    simp only [map_one,mul_one,zero_add] at hh ⊢
    have ht := congrArg (fun y => y*u^i) hh
    rw [← comp_coeff,← comp_coeff,pow_comp,add_comp,mul_comp,mul_comp,pow_comp,X_comp,
      mul_pow,← map_pow C] at ht
    simpa only [mul_assoc] using ht
  · intro i hi
    have hh := h.fourth i hi
    simp only [map_one,mul_one] at hh ⊢
    rw [← pow_comp,comp_coeff,comp_coeff,hh]
  · have hh := h.odd
    simp only [coeff_mul_C,comp_coeff,pow_one,pow_zero,mul_one,zero_mul,add_zero] at hh ⊢
    linear_combination u^21*hh
  rw [coeff_mul_C,comp_coeff,h.last,zero_mul,zero_mul]

end MF01.JetRadix
