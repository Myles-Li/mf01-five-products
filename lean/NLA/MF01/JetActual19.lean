import NLA.MF01.JetInput19

/-! The six actual constraints imply all reversed series identities
    used by the local checker. In the reversed quotient the coefficient
    of T^4 is the old remainder coefficient at X^8. -/
open Polynomial
namespace MF01.Hermite19.Jets
open JetRadix

variable {R : Type*} [CommRing R] {P S B L E U : R[X]}

lemma remnant (h : Six P S B L E) : (E-B*C (E.coeff 8)).natDegree ≤ 6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub,coeff_mul_C]
  by_cases he : 8 < i
  · rw [coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt he),
      coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt he),zero_mul,sub_self]
  have : i=7 ∨ i=8 := by omega
  rcases this with rfl|rfl
  · rw [h.skewE,sub_self]
  rw [h.topB,one_mul,sub_self]

lemma long (h : Six P S B L E) :
    (reflect 8 B*reflect 4 (L+C (E.coeff 8)))*X^20 =
      reflect 32 (B*(L+C (E.coeff 8))) := by
  have hd : (L+C (E.coeff 8)).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le h.degL (by rw [natDegree_C];decide)
  rw [← reflect_mul _ _ h.degB hd,← reflect_one 20,
    ← reflect_mul _ _ (natDegree_mul_le_of_le h.degB hd)
      (show (1:R[X]).natDegree ≤ 20 by simp),mul_one]

lemma reverse_rows (h : Six P S B L E) (hu : ∀ i, i≤25 → P.coeff (32-i)=U.coeff i) :
    JetRadix.Rows 1 U (reflect 16 S) (reflect 8 B) (reflect 4 (L+C (E.coeff 8))) 0 0 0 := by
  refine ⟨by rw [coeff_reflect,revAt_le (by decide),h.topS],
    by rw [coeff_reflect,revAt_le (by decide),h.topB],
    natDegree_reflect_le.trans (max_le le_rfl h.degS),
    natDegree_reflect_le.trans (max_le le_rfl h.degB),?_,?_,?_,?_⟩
  · intro i hi
    have hg : S^2 = P+(B*(L+C (E.coeff 8)))+(E-B*C (E.coeff 8)) := by
      rw [show S^2 = P+(S^2-P) by ring,h.quotient]
      ring
    rw [Pure.reflect_sq h.degS (by omega),show (16+16:ℕ)=32 from rfl,
      hg,coeff_add,coeff_eq_zero_of_natDegree_lt
        ((remnant h).trans_lt (show 6<32-i by omega)),add_zero,coeff_add,hu _ (by omega),
      map_one,mul_one,zero_mul,zero_add,long h,coeff_add,coeff_reflect,revAt_le (by omega)]
  · intro i hi
    have he := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (show 6<16-i by omega))
    rw [coeff_sub,sub_eq_zero] at he
    rw [map_one,mul_one,Pure.reflect_sq h.degB (by omega),coeff_reflect,revAt_le (by omega)]
    exact he
  · rw [coeff_reflect,revAt_le (by decide),coeff_add,coeff_C,if_neg (by decide),
      coeff_reflect,revAt_le (by decide),coeff_reflect,revAt_le (by decide),
      coeff_add,coeff_C,if_neg (by decide),mul_one,zero_mul,add_zero,add_zero,add_zero,
      mul_comm]
    exact h.skewL
  · have hd : (L+C (E.coeff 8)).natDegree ≤ 4 :=
      natDegree_add_le_of_degree_le h.degL (by rw [natDegree_C];decide)
    rw [coeff_reflect,revAt_eq_self_of_lt (by decide),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide))]

variable {V : ValuationSubring K} (c : CollisionInput V)

theorem original_rows : ∃ S B L : V[X],
    JetRadix.Rows 1 (original c.z c.a (c.b*3985034625) (localM c)) S B L 0 0 0 := by
  obtain ⟨_,_,_,_,h⟩ := Pure.shift c
  exact ⟨_,_,_,reverse_rows h (actual c)⟩

end MF01.Hermite19.Jets
