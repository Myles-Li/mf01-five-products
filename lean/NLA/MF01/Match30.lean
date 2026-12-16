import NLA.MF01.Order30

/-! Recover the two square completions and the positive-degree quotient,
    including the branch of zero quotient. -/

open Polynomial

namespace MF01

variable {P S B L E : ℝ[X]} {w : ℝ}

lemma recover30 (h : Rows P S B L E w) (A D Y R : ℝ[X]) {d : ℝ} (hd : d ≠ 0)
    (hA : A.coeff 16 = d) (hD : D.coeff 8 = -d) (hY : Y.coeff 0 = 0)
    (hW : (A^2+R).natDegree ≤ 15) (hJ : (D^2-C d*A).natDegree ≤ 7)
    (hF : ∀ i : ℕ, i < 4 → (A^2+R+D*Y).coeff (9+i) = 0)
    (hdy : Y.natDegree ≤ 4)
    (he : derivative (R+C (d^2)*P) = 0) :
    (A^2+R).natDegree ≤ 12 ∧ (D^2-C d*A).natDegree ≤ 6 ∧
    (2*d)*Y.coeff 3 + D.coeff 7 * Y.coeff 4 = 0 ∧
    d*(A^2+R+D*Y).coeff 7 + D.coeff 7 * (A^2+R+D*Y).coeff 8 = 0 := by
  have hdeg := derivative_eq_zero.mp he
  have hlow : ((C d*S)^2+R).natDegree ≤ 12 := by
    rw [show (C d*S)^2+R = (R+C (d^2)*P) + C (d^2)*(S^2-P) by rw [map_pow]; ring]
    exact natDegree_add_le_of_degree_le (by omega) ((natDegree_C_mul_le _ _).trans h.boundG)
  have hma := match_scaled_root A R d hd h.monicS h.degreeS hA (by omega) (by omega)
  have hlow' : ((C (-d)*B)^2-C d*A).natDegree ≤ 6 := by
    rw [hma,show (C (-d)*B)^2-C d*(C d*S) = C (d^2)*(B^2-S) by rw [map_neg,map_pow]; ring]
    exact (natDegree_C_mul_le _ _).trans h.boundJ
  have hmd := match_scaled_root D (-(C d*A)) (-d) (neg_ne_zero.mpr hd) h.monicB h.degreeB hD
    (by rw [← sub_eq_add_neg]; omega) (by rw [← sub_eq_add_neg]; omega)
  have hw : (A^2+R).natDegree ≤ 12 := by rw [hma]; exact hlow
  have hj : (D^2-C d*A).natDegree ≤ 6 := by rw [hmd]; exact hlow'
  have hdd : D.natDegree = 8 := by rw [hmd,natDegree_C_mul (neg_ne_zero.mpr hd),h.degreeB]
  have hdf : (A^2+R+D*Y).natDegree ≤ 8 := by
    have hhi : (A^2+R+D*Y).natDegree ≤ 12 :=
      natDegree_add_le_of_degree_le hw (natDegree_mul_le.trans (by omega))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hl : 12 < n
    · exact coeff_eq_zero_of_natDegree_lt (hhi.trans_lt hl)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
      exact hF _ (by omega)
  have hbase : A^2+R+D*(C d*L) = R+C (d^2)*P+C (d^2)*E := by
    have hp : P = S^2-(B*L+E) := by rw [← h.quotient]; ring
    rw [hma,hmd,hp,map_neg,map_pow]
    ring
  have hbase' : (A^2+R+D*(C d*L)).natDegree ≤ 8 := by
    rw [hbase]
    exact natDegree_add_le_of_degree_le (by omega) ((natDegree_C_mul_le _ _).trans h.boundE)
  have hy : Y = C d*L := by
    have diff : (D*(Y-C d*L)).natDegree ≤ 8 := by
      rw [show D*(Y-C d*L) = (A^2+R+D*Y) - (A^2+R+D*(C d*L)) by ring]
      exact (natDegree_sub_le _ _).trans (max_le hdf hbase')
    by_contra hne
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < D.natDegree)) (sub_ne_zero.mpr hne),
      hdd] at diff
    have heq := eq_C_of_natDegree_eq_zero (show (Y-C d*L).natDegree = 0 by omega)
    rw [coeff_sub,hY,coeff_C_mul,h.zeroL,mul_zero,sub_zero,map_zero] at heq
    exact hne (sub_eq_zero.mp heq)
  refine ⟨hw,hj,?_,?_⟩
  · rw [hy,hmd,coeff_C_mul,coeff_C_mul,coeff_C_mul,h.lowL.2]
    ring
  · have h7 := coeff_eq_zero_of_natDegree_lt
      (show (R+C (d^2)*P).natDegree < 7 by omega)
    have h8 := coeff_eq_zero_of_natDegree_lt
      (show (R+C (d^2)*P).natDegree < 8 by omega)
    rw [hy,hbase,coeff_add,h7,coeff_add,h8,hmd,coeff_C_mul,coeff_C_mul,coeff_C_mul,h.seventhE]
    ring

end MF01
