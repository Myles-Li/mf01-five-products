import NLA.MF01.IntegralRows
import NLA.MF01.ValuationTransfer

open Polynomial IsLocalRing

namespace MF01

variable {K : Type*} [Field K] {P S B L E : K[X]}

lemma Six.shift (h : Six P S B L E) (r : K) : Six (P+C r) S B L (E-C r) := by
  have hz : (C r).natDegree = 0 := natDegree_C r
  refine ⟨by rw [natDegree_add_C]; exact h.degP,?_,h.degS,h.topS,h.degB,h.topB,?_,
    h.degJ,?_,h.degL,h.zeroL,h.skewL,by rw [natDegree_sub_C]; exact h.degE,?_⟩
  · rw [coeff_add,h.topP,coeff_C,if_neg (by decide),add_zero]
  · rw [← sub_sub]
    exact (natDegree_sub_le _ _).trans (max_le h.degG (by omega))
  · rw [← sub_sub,h.quotient,add_sub_assoc]
  · rw [coeff_sub,coeff_sub,coeff_C,coeff_C,if_neg (by decide),if_neg (by decide),
      sub_zero,sub_zero,h.skewE]

lemma inverse_two_mem [CharZero K] (V : ValuationSubring K) {p : ℕ}
    (hchar : CharP (ResidueField V) p) (hp : 2 < p) : (2:K)⁻¹ ∈ V := by
  let _ : CharP (ResidueField V) p := hchar
  have hn : residue V (2:V) ≠ 0 := by
    intro he
    have hc : ((2:ℕ) : ResidueField V) = 0 := by
      rw [← map_natCast (residue V),Nat.cast_ofNat]
      exact he
    have hl := (CharP.cast_eq_zero_iff (ResidueField V) p 2).mp hc
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) hl
  have hu : IsUnit (2:V) := by
    by_contra h
    exact hn ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h))
  have hv : V.valuation (2:K) = 1 := by
    have hcast : ((2:V) : K) = 2 := by
      change V.toSubring.subtype 2 = 2
      rw [map_ofNat]
    rw [← hcast]
    exact (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff,map_inv₀,hv,inv_one]

/-- The polynomial P alone need be integral before reduction. In particular
    an unknown program need not have integral gate parameters. -/
lemma Six.reduce [CharZero K] (h : Six P S B L E) (V : ValuationSubring K)
    {p : ℕ} (hchar : CharP (ResidueField V) p) (hp : 2 < p)
    {A : V[X]} (he : A.map V.toSubring.subtype = P) :
    ∃ s b l e, Six (A.map (residue V)) s b l e := by
  have hi : CoeffIn V.toSubring P := by
    intro n
    rw [← he,coeff_map]
    exact (A.coeff n).property
  obtain ⟨a,s,b,l,e,hh,ha,_,_,_,_⟩ :=
    h.lift hi (by norm_num) (inverse_two_mem V hchar hp)
  have hA : A = a :=
    Polynomial.map_injective _ Subtype.val_injective (he.trans ha.symm)
  rw [hA]
  exact ⟨_,_,_,_,hh.map (residue V)⟩

lemma dil_C (z : K) (d : ℕ) (r : K) : dil z d (C r) = C (r*z^d) := by
  ext i
  rw [dil_coeff z (by rw [natDegree_C];omega),coeff_C,coeff_C]
  by_cases hi : i = 0 <;> simp [hi]

lemma dil_mul_C_left (z : K) (d : ℕ) (r : K) {n : ℕ} (hp : P.natDegree ≤ n) :
    dil z (d+n) (C r * P) = C (r*z^d) * dil z n P := by
  rw [dil_mul z (show (C r).natDegree ≤ d by rw [natDegree_C];omega) hp,dil_C]

lemma dil_X (z : K) : dil z 1 X = X := by
  ext i
  rw [dil_coeff z natDegree_X_le,coeff_X]
  by_cases hi : 1 = i
  · subst i; simp
  · simp [hi]

lemma dil_pow (z : K) {n : ℕ} (hp : P.natDegree ≤ n) (e : ℕ) :
    dil z (e*n) (P^e) = (dil z n P)^e := by
  induction e with
  | zero =>
    rw [pow_zero,pow_zero,zero_mul,← C_1,dil_C,pow_zero,mul_one]
  | succ e ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul,dil_mul z (show (P^e).natDegree ≤ e*n by
      rw [natDegree_pow];exact Nat.mul_le_mul_left _ hp) hp,ih]

lemma dil_X_add_one (z : K) : dil z 1 (X+1) = X+C z := by
  rw [← C_1,dil_add z natDegree_X_le (by rw [natDegree_C];decide),dil_C,dil_X,pow_one,one_mul]

lemma dil_X_sub_one (z : K) : dil z 1 (X-1) = X-C z := by
  rw [← C_1,dil_sub z natDegree_X_le (by rw [natDegree_C];decide),dil_C,dil_X,pow_one,one_mul]

end MF01
