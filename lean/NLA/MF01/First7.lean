import NLA.MF01.RootFree19
import Mathlib.Algebra.Polynomial.Reverse

/-! Split the first high row before doing any elimination.
Taking the eighth power reduces the calculation to three coefficients. -/
open Polynomial
namespace MF01.Sat7
open Hermite19 (power_error)

variable {K : Type*} [Field K] {P S B L E : K[X]}

noncomputable def header (z a b c d : K) : K[X] :=
  X^32+C a*X^31+C b*X^30+C c*X^29+C d*X^28+
  C (z^7)*X^25+C (z^7*a)*X^24+C (z^7*b)*X^23+C (z^7*c)*X^22+
  C (z^7*(d+5*(z^4-a*z^3+b*z^2-c*z+d)))*X^21

noncomputable def front (z a b c d : K) : K[X] :=
  1+C a*X^1+C b*X^2+C c*X^3+C d*X^4+
  C (z^7)*X^7+C (z^7*a)*X^8+C (z^7*b)*X^9+C (z^7*c)*X^10+
  C (z^7*(d+5*(z^4-a*z^3+b*z^2-c*z+d)))*X^11

lemma reversed (z a b c d : K) : reflect 32 (header z a b c d) = front z a b c d := by
  simp only [header,front,reflect_add,reflect_C_mul_X_pow,reflect_monomial]
  rfl

lemma high_sq (h : Six P S B L E) (i : ℕ) (hi : i ≤ 9) :
    ((reflect 8 B)^8).coeff i = ((reflect 32 P)^2).coeff i := by
  have hd4 : (B^4).natDegree ≤ 32 := by rw [natDegree_pow];have := h.degB;omega
  have hb2 : (B^2).natDegree ≤ 16 := by rw [natDegree_pow];have := h.degB;omega
  have he2 : (B^4-S^2).natDegree ≤ 22 := by
    simpa only [← pow_mul] using power_error hb2 h.degS h.degJ 1
  have he4 : (B^4-P).natDegree ≤ 22 := by
    rw [show B^4-P=(B^4-S^2)+(S^2-P) by ring]
    exact natDegree_add_le_of_degree_le he2 (h.degG.trans (by decide))
  have hb : (B^8-P^2).natDegree ≤ 54 := by
    simpa only [← pow_mul] using power_error hd4 h.degP he4 1
  have he := coeff_eq_zero_of_natDegree_lt (show (B^8-P^2).natDegree < 64-i by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have r2 : (reflect 8 B)^2 = reflect 16 (B^2) := by
    rw [sq,sq,← reflect_mul B B h.degB h.degB]
  have r4 : (reflect 8 B)^4 = reflect 32 (B^4) := by
    rw [show 4=2*2 from rfl,pow_mul,pow_mul,r2,sq,sq (B^2),← reflect_mul _ _ hb2 hb2]
  have r8 : (reflect 8 B)^8 = reflect 64 (B^8) := by
    rw [show (8:ℕ)=4*2 from rfl,pow_mul,pow_mul,r4,sq,sq,← reflect_mul _ _ hd4 hd4]
  rw [r8,sq,← reflect_mul P P h.degP h.degP,coeff_reflect,coeff_reflect,revAt_le (by omega),
    ← sq]
  exact he

variable [CharP K 7]

lemma eighth (q : K[X]) (hd : q.natDegree ≤ 8) (n : ℕ) (hn : n%7 ≥ 2 ∨ n<7) :
    (q^8).coeff n = (q.coeff (n/7))^7 * q.coeff (n%7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [show (8:ℕ)=7+1 from rfl,pow_succ,← map_frobenius_expand 7,coeff_mul]
  have hmem : (7*(n/7),n%7) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [coeff_map,coeff_expand_mul' (by decide : 0 < 7),frobenius_def]
  · rintro ⟨i,j⟩ hij hne
    have hs : i+j=n := Finset.mem_antidiagonal.mp hij
    by_cases hj : 8 < j
    · exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj))
    have hn' : ¬ 7 ∣ i := by
      intro h'
      obtain ⟨k,hk⟩ := h'
      apply hne
      exact Prod.ext (show i=7*(n/7) by omega) (show j=n%7 by omega)
    rw [coeff_map,coeff_expand (by decide : 0 < 7),if_neg hn',map_zero,zero_mul]

theorem first {z a b c d : K} (h : Six (header z a b c d) S B L E) :
    a = z ∨ b = 3*a^2 := by
  let q := reflect 8 B
  have hd : q.natDegree ≤ 8 := natDegree_reflect_le.trans (max_le le_rfl h.degB)
  have h0 : q.coeff 0 = 1 := by rw [show q = _ from rfl,coeff_reflect,revAt_le (by decide)];exact h.topB
  have rows (i : ℕ) (hi : i ≤ 9) (hj : i%7 ≥ 2 ∨ i<7) :
      (q.coeff (i/7))^7*q.coeff (i%7) = ((front z a b c d)^2).coeff i := by
    rw [← eighth q hd i hj,show q = _ from rfl,high_sq h i hi,reversed]
  have h1 := rows 1 (by decide) (by decide)
  have h2 := rows 2 (by decide) (by decide)
  have h9 := rows 9 (by decide) (by decide)
  norm_num only [Nat.reduceDiv,Nat.reduceMod,h0,one_pow,one_mul] at h1 h2 h9
  have conv (i : ℕ) : ((front z a b c d)^2).coeff i =
      ∑ j ∈ Finset.range (i+1), (front z a b c d).coeff j * (front z a b c d).coeff (i-j) := by
    rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => (front z a b c d).coeff j * (front z a b c d).coeff k) i]
  rw [h1,h2,conv,conv,conv] at h9
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,front,coeff_add,
    coeff_C_mul_X_pow,coeff_one] at h9
  norm_num at h9
  have h7 : (7:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have h2n : (2:K) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):K) ≠ 0 from fun hh =>
      (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 _).mp hh))
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he : 2*((a-z)^7*(a^2+2*b)) = 0 := by
    rw [sub_pow_char]
    rw [← two_mul,mul_pow,show (2:K)^7=2 from (map_ofNat (frobenius K 7) 2)] at h9
    linear_combination h9
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h2n) with h|h
  · exact .inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
  right
  apply mul_left_cancel₀ h2n
  linear_combination h - a^2*h7

end MF01.Sat7
