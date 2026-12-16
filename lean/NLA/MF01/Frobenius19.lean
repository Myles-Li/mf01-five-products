import NLA.MF01.Sparse19
import Mathlib.Algebra.Polynomial.Expand

/-! Four high equations without recursive root extraction in characteristic 19. -/

open Polynomial

namespace MF01.Hermite19

variable {F : Type*} [Field F] {P S B L E : F[X]}

lemma power_error {f g : F[X]} {d r : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (he : (f-g).natDegree ≤ r) (k : ℕ) :
    (f^(k+1)-g^(k+1)).natDegree ≤ d*k + r := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [show f^(k+1+1)-g^(k+1+1) = (f^(k+1)-g^(k+1))*f + g^(k+1)*(f-g) by ring]
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le_of_le ih hf).trans
      rw [Nat.mul_succ]
      omega
    · have he' : (g^(k+1)).natDegree ≤ d*(k+1) := by
        rw [natDegree_pow,Nat.mul_comm d]
        exact Nat.mul_le_mul_left _ hg
      exact natDegree_mul_le_of_le he' he

variable [CharP F 19]

lemma power20_coeff (q : F[X]) (hd : q.natDegree < 19) (n : ℕ) :
    (q^20).coeff n = (q.coeff (n/19))^19 * q.coeff (n%19) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [show (20:ℕ)=19+1 from rfl,pow_succ,← map_frobenius_expand 19,coeff_mul]
  have hmem : (19*(n/19),n%19) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [coeff_map,coeff_expand_mul' (by decide : 0 < 19),frobenius_def]
  · rintro ⟨i,j⟩ hij hne
    have hs : i+j=n := Finset.mem_antidiagonal.mp hij
    by_cases hj : 19 ≤ j
    · exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt (hd.trans_le hj))
    have hn : ¬ 19 ∣ i := by
      intro hi
      obtain ⟨k,hk⟩ := hi
      apply hne
      exact Prod.ext (show i=19*(n/19) by omega) (show j=n%19 by omega)
    rw [coeff_map,coeff_expand (by decide : 0 < 19),if_neg hn,map_zero,zero_mul]

lemma frobenius_rows (h : Six P S B L E) :
    (P^5).coeff 151 = 0 ∧ (P^10).coeff 303 = 0 ∧ (P^10).coeff 302 = 0 ∧
      (P^10).coeff 301 = (S.coeff 15)^19 := by
  have hd2 : (S^2).natDegree ≤ 32 := by rw [natDegree_pow]; have := h.degS; omega
  have hd4 : (B^4).natDegree ≤ 32 := by rw [natDegree_pow]; have := h.degB; omega
  have hb2 : (B^2).natDegree ≤ 16 := by rw [natDegree_pow]; have := h.degB; omega
  have he2 : (B^4-S^2).natDegree ≤ 22 := by
    simpa only [← pow_mul] using power_error hb2 h.degS h.degJ 1
  have he4 : (B^4-P).natDegree ≤ 22 := by
    rw [show B^4-P=(B^4-S^2)+(S^2-P) by ring]
    exact natDegree_add_le_of_degree_le he2 (h.degG.trans (by decide))
  have hb : (B^20-P^5).natDegree ≤ 150 := by
    simpa only [← pow_mul] using power_error hd4 h.degP he4 4
  have hs : (S^20-P^10).natDegree ≤ 300 := by
    simpa only [← pow_mul] using power_error hd2 h.degP h.degG 9
  have hb' := coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by decide : 150 < 151))
  have hs' (n : ℕ) (hn : 300 < n) : (P^10).coeff n =
      (S.coeff (n/19))^19 * S.coeff (n%19) := by
    have he := coeff_eq_zero_of_natDegree_lt (hs.trans_lt hn)
    rw [coeff_sub,sub_eq_zero,power20_coeff S (h.degS.trans_lt (by decide))] at he
    exact he.symm
  rw [coeff_sub,sub_eq_zero,power20_coeff B (h.degB.trans_lt (by decide))] at hb'
  refine ⟨?_,?_,?_,?_⟩
  · rw [← hb',coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by decide : 8 < 151%19)),mul_zero]
  · rw [hs' 303 (by decide),coeff_eq_zero_of_natDegree_lt
      (h.degS.trans_lt (by decide : 16 < 303%19)),mul_zero]
  · rw [hs' 302 (by decide),coeff_eq_zero_of_natDegree_lt
      (h.degS.trans_lt (by decide : 16 < 302%19)),mul_zero]
  · rw [hs' 301 (by decide),show 301%19=(16:ℕ) by decide,h.topS,mul_one]

lemma power_rows (h : Six P S B L E) :
    (∀ i, S.coeff i = (P^10).coeff (304+i)) ∧
    (∀ i, B.coeff i = (P^5).coeff (152+i)) := by
  have hd2 : (S^2).natDegree ≤ 32 := by rw [natDegree_pow]; have := h.degS; omega
  have hd4 : (B^4).natDegree ≤ 32 := by rw [natDegree_pow]; have := h.degB; omega
  have hb2 : (B^2).natDegree ≤ 16 := by rw [natDegree_pow]; have := h.degB; omega
  have he2 : (B^4-S^2).natDegree ≤ 22 := by
    simpa only [← pow_mul] using power_error hb2 h.degS h.degJ 1
  have he4 : (B^4-P).natDegree ≤ 22 := by
    rw [show B^4-P=(B^4-S^2)+(S^2-P) by ring]
    exact natDegree_add_le_of_degree_le he2 (h.degG.trans (by decide))
  have hb : (B^20-P^5).natDegree ≤ 150 := by
    simpa only [← pow_mul] using power_error hd4 h.degP he4 4
  have hs : (S^20-P^10).natDegree ≤ 300 := by
    simpa only [← pow_mul] using power_error hd2 h.degP h.degG 9
  constructor
  · intro i
    by_cases hi : 16 < i
    · have hP := h.degP
      rw [coeff_eq_zero_of_natDegree_lt (h.degS.trans_lt hi),coeff_eq_zero_of_natDegree_lt
        (show (P^10).natDegree < 304+i by rw [natDegree_pow];omega)]
    have he := coeff_eq_zero_of_natDegree_lt (show (S^20-P^10).natDegree < 304+i by omega)
    rw [coeff_sub,sub_eq_zero,power20_coeff S (h.degS.trans_lt (by decide)),
      show (304+i)/19=16 by omega,show (304+i)%19=i by omega,h.topS,one_pow,one_mul] at he
    exact he
  · intro i
    by_cases hi : 8 < i
    · have hP := h.degP
      rw [coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt hi),coeff_eq_zero_of_natDegree_lt
        (show (P^5).natDegree < 152+i by rw [natDegree_pow];omega)]
    have he := coeff_eq_zero_of_natDegree_lt (show (B^20-P^5).natDegree < 152+i by omega)
    rw [coeff_sub,sub_eq_zero,power20_coeff B (h.degB.trans_lt (by decide)),
      show (152+i)/19=8 by omega,show (152+i)%19=i by omega,h.topB,one_pow,one_mul] at he
    exact he

end MF01.Hermite19
