import NLA.MF01.IntPoly
import NLA.MF01.Bridge

/-! Soundness of the small certificate for contact sums of 33. -/

open Polynomial

namespace MF01

variable {a b : ℕ} {P S B L E : ℝ[X]} {w t : ℝ}

lemma derivative33 (h : Rows P S B L E w)
    (ha : (X+1)^a ∣ P + C t) (hb : (X-1)^b ∣ P - C t)
    (hab : a+b = 33) (ha' : 0 < a) (hb' : 0 < b) :
    derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) := by
  have hdvd : (X+1)^(a-1) * (X-1)^(b-1) ∣ derivative P := by
    apply endpoint_coprime.pow.mul_dvd
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd ha
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd hb
  have hm : ((X+1:ℝ[X])^(a-1) * (X-1)^(b-1)).Monic := by
    simpa using ((monic_X_add_C (1:ℝ)).pow (a-1)).mul ((monic_X_sub_C 1).pow (b-1))
  obtain ⟨q,hq⟩ := hdvd
  have hne : derivative P ≠ 0 := derivative_ne_zero.mpr (by rw [h.degreeP]; decide)
  have hnq : q ≠ 0 := by
    intro he
    rw [he,mul_zero] at hq
    exact hne hq
  have hdeg : q.natDegree = 0 := by
    have he := congrArg natDegree hq
    rw [natDegree_derivative, h.degreeP, natDegree_mul hm.ne_zero hnq, endpoint_factor_degree] at he
    omega
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_derivative,h.monicP.leadingCoeff,h.degreeP,leadingCoeff_mul,
    hm.leadingCoeff, one_mul,one_mul] at hl
  norm_num at hl
  have eq : q = C (32:ℝ) := by
    rw [hl,← coeff_natDegree,hdeg]
    exact eq_C_of_natDegree_eq_zero hdeg
  rw [hq,eq,mul_comm]

/-- The witness A is a scaled square root through degree 16. The nonzero
    degree-15 discrepancy R cannot be accounted for by a degree-12 error. -/
lemma discrepancy33 (h : Rows P S B L E w) (A R : ℝ[X]) (d : ℝ) (hd : d ≠ 0)
    (hA : A.coeff 16 = d) (hR : R.natDegree = 15)
    (he : derivative (A^2 - R) = C (d^2) * derivative P) : False := by
  have hz : derivative (A^2 - R - C (d^2)*P) = 0 := by
    rw [map_sub,he,derivative_mul,derivative_C,zero_mul,zero_add,sub_self]
  have hdeg := derivative_eq_zero.mp hz
  have hf : ((A - C d*S)*(A + C d*S)).natDegree = 15 := by
    have hlow : (A^2 - R - C (d^2)*P - C (d^2)*(S^2-P)).natDegree ≤ 12 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by omega) ((natDegree_C_mul_le _ _).trans h.boundG)
    rw [show (A - C d*S)*(A + C d*S) = R + (A^2 - R - C (d^2)*P - C (d^2)*(S^2-P))
      by rw [map_pow]; ring, natDegree_add_eq_left_of_natDegree_lt (by omega),hR]
  have hcoeff : (A + C d*S).coeff 16 ≠ 0 := by
    rw [coeff_add,hA,coeff_C_mul,monic_coeff_at h.monicS h.degreeS,mul_one,← two_mul]
    exact mul_ne_zero (by norm_num) hd
  have high := le_natDegree_of_ne_zero hcoeff
  have hn := ne_zero_of_natDegree_gt (show 0 < ((A-C d*S)*(A+C d*S)).natDegree by omega)
  rw [mul_ne_zero_iff] at hn
  rw [natDegree_mul hn.1 hn.2] at hf
  omega

lemma ZPoly.exclude33 (A R : List ℤ) (hab : a+b = 33) (ha' : 0 < a) (hb' : 0 < b)
    (ok : valid a b A R = true) : ¬ Candidate a b := by
  rintro ⟨P,S,B,L,E,w,t,h,_,ha,hb⟩
  simp only [valid, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨hd,hR⟩,h15⟩,he⟩ := ok
  have had : (A.getD 16 0 : ℝ) ≠ 0 := by exact_mod_cast hd
  apply discrepancy33 h (poly A) (poly R) _ had (poly_coeff _ _) (poly_degree _ hR h15)
  have hu := congrArg poly he
  rw [poly_diff, poly_add, poly_mul, poly_scale,poly_scale,poly_mul,poly_pow,poly_pow] at hu
  have hp : poly [1,1] = X + 1 := by simp [poly, add_comm]
  have hn : poly [-1,1] = X - 1 := by simp [poly, sub_eq_add_neg,add_comm]
  rw [hp,hn,Int.cast_neg,Int.cast_one,map_neg,map_one,neg_one_mul,← sub_eq_add_neg,← sq] at hu
  rw [hu,derivative33 h ha hb hab ha' hb',← mul_assoc _ (C (32:ℝ)),← map_mul]
  congr 2
  push_cast
  ring

end MF01
