import NLA.MF01.LastRem13

/-! The (10,17) pair at 17. The exact endpoint identity is kept in
characteristic zero. The collision chart may have an extra degree-26 term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Ten17
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
local notation "π" => residue V
variable (c : LocalData V 10 17)

section
variable {R : Type*} [CommRing R]

lemma sixteenth_block (z : R) : (block z 9 16).coeff 16=1311*z^9 := by
  have hc (A B : R[X]) (i : ℕ) : (A*B).coeff i=
      ∑ j ∈ Finset.range (i+1), A.coeff j*B.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => A.coeff j*B.coeff k)]
  rw [block,sub_eq_add_neg,← map_neg,hc]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring
end

lemma exact_mid : 17*c.U.coeff 17=26*1311*c.z^9*c.U.coeff 26 := by
  have he := congrArg (fun P : V[X] => P.coeff 16)
    (c.derivative_eq (by decide) (by decide))
  norm_num only [coeff_derivative,coeff_mul_C,Nat.reduceSub,Nat.reduceAdd,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,sixteenth_block] at he
  linear_combination he

variable [CharP (ResidueField V) 17]

lemma separate : π c.z=0 ∨ π (c.U.coeff 26)=0 := by
  have h17 : (17:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 17
  have he := congrArg π (exact_mid c)
  simp only [map_mul,map_pow,map_ofNat,h17,zero_mul] at he
  have hu : (26:ResidueField V)*1311=1 := by
    linear_combination 2005*h17
  rw [hu,one_mul] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · exact .inl (by by_contra hn;exact pow_ne_zero _ hn h)
  exact .inr h

lemma remainder17 :
    c.U.map π=C (π (c.U.coeff 26))*X^26+C (π (c.U.coeff 17))*X^17+C (π (c.U.coeff 0)) := by
  have hd : derivative (c.U.map π)=X^25*C (π (c.U.coeff 26)*26) := by
    rw [derivative_map,c.derivative_eq (by decide) (by decide),Polynomial.map_mul,
      block_map,Polynomial.map_C,map_mul,map_natCast]
    norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat]
    rcases separate c with h|h
    · rw [h,block,map_zero,add_zero,sub_zero,← pow_add]
    rw [h,zero_mul,map_zero,mul_zero,mul_zero]
  have hu : (c.U.map π).natDegree≤26 := natDegree_map_le.trans
    (Nat.le_of_lt_succ (c.degU (by decide)))
  ext i
  rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h0 : i=0
  · subst i;norm_num [coeff_map]
  by_cases h1 : i=17
  · subst i;norm_num [coeff_map]
  by_cases h2 : i=26
  · subst i;norm_num [coeff_map]
  rw [if_neg h0,if_neg h1,if_neg h2,zero_add,zero_add]
  by_cases hi : 26 < i
  · exact coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  have hn : (i:ResidueField V)≠0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ResidueField V) 17 i).mp h
    omega
  have he := congrArg (fun P : (ResidueField V)[X] => P.coeff (i-1)) hd
  simp only [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ i),coeff_mul_C,coeff_X_pow,
    if_neg (by omega : i-1≠25),zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hn

end MF01.LastGate.Ten17
