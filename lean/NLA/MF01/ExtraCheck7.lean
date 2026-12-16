import NLA.MF01.ExtraPoly7

/-! Identify the two square-root polynomials and the fifth necessary
coefficient identity, also over nonreduced commutative rings. -/
open Polynomial
namespace MF01.Extra7
variable {R : Type*} [CommRing R] {A S B L E : R[X]}

lemma fifth (h : Six A S B L E) :
    2*(S^2-A).coeff 11-3*B.coeff 7*(S^2-A).coeff 12 = 0 := by
  have hb : (B-X^8).natDegree ≤ 7 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sub,coeff_X_pow]
    split_ifs with h'
    · rw [h',h.topB,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (h.degB.trans_lt (by omega)),sub_zero]
  have h11 : (B*L).coeff 11 = B.coeff 7 * L.coeff 4 + L.coeff 3 := by
    rw [show B*L=(B-X^8)*L+X^8*L by ring,coeff_add,
      show 11=7+4 from rfl,coeff_mul_add_eq_of_natDegree_le hb h.degL,coeff_sub,
      coeff_X_pow,if_neg (by decide),sub_zero,show 7+4=3+8 from rfl,coeff_X_pow_mul]
  rw [h.quotient,coeff_add,coeff_add,h11,show 12=8+4 from rfl,
    coeff_mul_add_eq_of_natDegree_le h.degB h.degL,h.topB,
    coeff_eq_zero_of_natDegree_lt (show E.natDegree < 11 from h.degE.trans_lt (by decide)),
    coeff_eq_zero_of_natDegree_lt (show E.natDegree < 8+4 from h.degE.trans_lt (by decide))]
  linear_combination h.skewL

variable (p : Point R)

def sqErr (s a : P) := diff (mul s s) a
def skew (s a b : P) : J :=
  let f := sqErr s a
  ((J.num 2).prod (atJ f 11)).plus
    (((J.num 3).prod (atJ b 7)).prod (atJ f 12)).neg

lemma pol_sqErr (s a : P) :
    pol p (sqErr s a) = (pol p s)^2 - pol p a := by rw [sqErr,pol_diff,pol_mul,sq]

lemma identify (hu : IsUnit (2:R)) {n : ℕ} {s a : P}
    (hd : S.natDegree ≤ n) (ht : S.coeff n = 1)
    (he : (S^2-pol p a).natDegree < n)
    (hv : s.length ≤ n+1) (ht' : atJ s n = J.num 1)
    (hh : ((sqErr s a).drop n).all J.zero = true) : S = pol p s := by
  have hq := pol_drop p hh
  rw [pol_sqErr] at hq
  have h : C (0:R) ∣ S-pol p s := by
    apply high_dvd (n:=n) (A:=S+pol p s) (natDegree_add_le_of_degree_le hd (pol_bound p hv))
    · rw [coeff_add,ht,pol_at,ht',J.eval_num,Int.cast_one,one_add_one_eq_two]
      exact hu
    intro i
    left
    rw [show (S+pol p s)*(S-pol p s) = (S^2-pol p a)-((pol p s)^2-pol p a) by ring,
      coeff_sub,coeff_eq_zero_of_natDegree_lt (he.trans_le (by omega)),
      hq _ (by omega),sub_zero]
  rwa [map_zero,zero_dvd_iff,sub_eq_zero] at h

lemma eval_zero {x y : J} (h : (x.plus y.neg).zero=true) :
    x.eval p = y.eval p := by
  have h' := J.sound p h
  rwa [J.eval_plus,J.eval_neg,← sub_eq_add_neg,sub_eq_zero] at h'

lemma skew_zero {s a b : P} (h : Six (pol p a) (pol p s) (pol p b) L E) :
    (skew s a b).eval p = 0 := by
  simp only [skew,J.eval_plus,J.eval_prod,J.eval_neg,J.eval_num,Int.cast_ofNat,
    ← pol_at,pol_sqErr,← sub_eq_add_neg]
  exact fifth h

end MF01.Extra7
