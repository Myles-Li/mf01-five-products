import NLA.MF01.StrictPowers

/-! Binomial coefficient identities used to filter the low-degree inputs.
The proofs hold over arbitrary extensions of the residue field. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F]

lemma pow_shift_coeff (A : F[X]) (x : F) (m n k : ℕ) :
    ((A+C x*X^m)^n).coeff k=
      ∑ i ∈ Finset.range (n+1), (if m*i≤k then
        x^i*(A^(n-i)).coeff (k-m*i) else 0)*(n.choose i:F) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_natCast,mul_pow,← map_pow,← pow_mul,mul_right_comm,coeff_mul_X_pow',
    coeff_C_mul]

lemma binom_coeff (x : F) (n k : ℕ) :
    ((1+C x*X)^n).coeff k=x^k*(n.choose k:F) := by
  have he := pow_shift_coeff (1:F[X]) x 1 n k
  rw [pow_one] at he
  rw [he,Finset.sum_eq_single k]
  · simp
  · intro i _ h
    by_cases hi : i≤k
    · simp [hi,coeff_one,show k-i≠0 by omega]
    simp [hi]
  intro h
  have hk : n<k := by simpa using h
  simp [Nat.choose_eq_zero_of_lt hk]

lemma quad_coeff (x y : F) (n k : ℕ) :
    ((1+C x*X+C y*X^2)^n).coeff k=
      ∑ i ∈ Finset.range (n+1), (if 2*i≤k then
        y^i*(x^(k-2*i)*((n-i).choose (k-2*i):F)) else 0)*(n.choose i:F) := by
  rw [pow_shift_coeff]
  simp only [binom_coeff]

lemma low_two {U : F[X]} (h0 : U.coeff 0=1) (hd : U.natDegree≤2) :
    U=1+C (U.coeff 1)*X+C (U.coeff 2)*X^2 := by
  ext i
  rw [coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_one]
  by_cases h : i≤2
  · have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl|rfl|rfl <;> norm_num [h0]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),add_zero,add_zero]

variable [CharP F 13]

lemma zero13 : (13:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 13

lemma ninth_two (x y : F) :
    ((1+C x*X+C y*X^2)^10).coeff 9= -x*(y+3*x^2)^4 := by
  rw [quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (7*x^9+36*x^7*y+198*x^5*y^2+324*x^3*y^3+97*x*y^4)*(zero13 (F:=F))

end MF01.LastGate
