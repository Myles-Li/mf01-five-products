import NLA.MF01.CrossLiftThickSystem

/-! Weight rescaling over an arbitrary commutative ring.
    Negative weights arise after division by γ and γ². -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [CommRing F]

noncomputable def wtU (v : Fˣ) (n : ℤ) (a : F) : F := ↑(v^n)*a

noncomputable def twist (v : Fˣ) (n : ℤ) (P : F[X]) :=
  ∑ i ∈ P.support, C (wtU v (n-i) (P.coeff i))*X^i

namespace Weight
variable (v : Fˣ) (n m : ℤ) (a b : F) (P Q : F[X])

lemma zero : wtU v n 0=0 := mul_zero _
lemma iden : wtU v 0 a=a := by simp [wtU]
lemma add : wtU v n a+wtU v n b=wtU v n (a+b) := (mul_add _ _ _).symm
lemma sub : wtU v n a-wtU v n b=wtU v n (a-b) := (mul_sub _ _ _).symm
lemma mul : wtU v n a*wtU v m b=wtU v (n+m) (a*b) := by
  rw [wtU,wtU,wtU,zpow_add,Units.val_mul]
  ring
lemma twice : 2*wtU v n a=wtU v n (2*a) := by unfold wtU;ring
lemma pow (i : ℕ) : (wtU v n a)^i=wtU v (n*i) (a^i) := by
  rw [wtU,wtU,mul_pow,zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val]

lemma coeff (i : ℕ) : (twist v n P).coeff i=wtU v (n-i) (P.coeff i) := by
  rw [twist,finsetSum_coeff,Finset.sum_eq_single i,coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hn
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hn)]
  intro hn
  rw [coeff_C_mul_X_pow,if_pos rfl,notMem_support_iff.mp hn,zero]

lemma deg (k : ℕ) (h : P.natDegree≤k) : (twist v n P).natDegree≤k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),zero]

lemma prod : twist v (n+m) (P*Q)=twist v n P*twist v m Q := by
  ext i
  rw [coeff,coeff_mul,coeff_mul,wtU,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b=i := Finset.mem_antidiagonal.mp hab
  change wtU v (n+m-i) (P.coeff a*Q.coeff b)=
    (twist v n P).coeff a*(twist v m Q).coeff b
  rw [coeff,coeff,mul]
  congr 1
  omega

lemma plus : twist v n (P+Q)=twist v n P+twist v n Q := by
  ext i
  rw [coeff,coeff_add,coeff_add,coeff,coeff,add]

lemma minus : twist v n (P-Q)=twist v n P-twist v n Q := by
  ext i
  rw [coeff,coeff_sub,coeff_sub,coeff,coeff,sub]

lemma monomial (i : ℕ) :
    twist v n (C a*X^i)=C (wtU v (n-i) a)*X^i := by
  ext j
  rw [coeff,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases h : j=i
  · rw [if_pos h,if_pos h,h]
  rw [if_neg h,if_neg h,zero]

lemma constant : twist v n (C a)=C (wtU v n a) := by simpa using monomial v n a 0

lemma Xpow (i : ℕ) : twist v i (X^i)=X^i := by
  simpa only [map_one,one_mul,sub_self,iden] using monomial v i 1 i

end Weight
end MF01.LastGate.CrossLift
