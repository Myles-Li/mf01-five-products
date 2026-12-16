import NLA.MF01.LastModel27

/-! The balanced and off-center degree-26 blocks share the same
degree-25 correction. In the balanced chart its leading coefficient
can survive only at coalescing endpoints. -/
open Polynomial IsLocalRing
namespace MF01.LastGate

variable {F : Type*} [Field F] [CharP F 13]

lemma char13 : (13:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 13

lemma block_middle (z : F) : (block z 12 12).coeff 12=z^12 := by
  have he : block z 12 12=expand F 2 ((X+C (-(z^2)))^12) := by
    rw [block,← mul_pow,map_pow,map_add,expand_X,expand_C,map_neg,map_pow]
    congr 1
    ring
  rw [he,coeff_expand (by decide : 0<2),if_pos (by decide),coeff_X_add_C_pow]
  have h924 : (924:F)=1 := by linear_combination 71*(char13 (F:=F))
  rw [show Nat.choose 12 (12/2)=924 by decide,show ((924:ℕ):F)=1 from h924]
  norm_num
  ring

lemma correction_deriv (z g : F) :
    derivative (C g*block z 12 13)=block z 11 13*C (g*25) := by
  rw [derivative_C_mul,block,derivative_mul,derivative_pow,derivative_pow,
    derivative_X_add_C,derivative_X_sub_C,show ((13:ℕ):F)=0 from char13,map_zero,
    zero_mul,zero_mul,mul_zero,add_zero,mul_one,block]
  have h25 : (25:F)=12 := by linear_combination (char13 (F:=F))
  rw [h25,map_mul,show ((12:ℕ):F)=(12:F) from rfl,show 12-1=11 from rfl]
  ring

lemma sparse25 {A : F[X]} (h : A.natDegree≤25) (hd : derivative A=0) :
    A=C (A.coeff 13)*X^13+C (A.coeff 0) := by
  ext i
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
  by_cases hi : i=0
  · subst i;norm_num
  by_cases hj : i=13
  · subst i;norm_num
  rw [if_neg hj,if_neg hi,zero_add]
  by_cases hk : i=26
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact sparse (h.trans (by decide)) hd hi hj hk

def Pair26 (a b : ℕ) := (a=12 ∧ b=14) ∨ (a=13 ∧ b=13)

namespace LocalData
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharP (ResidueField V) 13] {a b : ℕ} (c : LocalData V a b)
local notation "π" => residue V

omit [CharP (ResidueField V) 13] in
lemma rem_deriv26 (hp : Pair26 a b) :
    derivative (c.U.map π)=block (π c.z) (a-1) (b-1)*C (π (c.U.coeff 25)*25) := by
  have hs : a+b=26 := by unfold Pair26 at hp;omega
  have ha : 1≤a := by unfold Pair26 at hp;omega
  have hb : 1≤b := by unfold Pair26 at hp;omega
  rw [derivative_map,c.derivative_eq ha hb,hs,Polynomial.map_mul,block_map,
    Polynomial.map_C,map_mul,map_natCast]
  rfl

lemma balanced_constraint (c : LocalData V 13 13) :
    π (c.U.coeff 25)=0 ∨ π c.z=0 := by
  have he := congrArg (fun f : (ResidueField V)[X] => f.coeff 12)
    (c.rem_deriv26 (.inr ⟨rfl,rfl⟩))
  simp only [coeff_derivative,coeff_mul_C,show 13-1=12 from rfl,block_middle] at he
  have h13 : ((12:ℕ):ResidueField V)+1=0 := by
    norm_num
    exact char13
  rw [h13,mul_zero,eq_comm] at he
  have h25 : (25:ResidueField V)≠0 := by
    exact_mod_cast (show ((25:ℕ):ResidueField V)≠0 from fun he =>
      (by decide : ¬13 ∣ 25) ((CharP.cast_eq_zero_iff _ 13 _).mp he))
  rcases mul_eq_zero.mp he with h|h
  · exact .inr (by by_contra hn;exact pow_ne_zero 12 hn h)
  · exact .inl ((mul_eq_zero.mp h).resolve_right h25)

lemma rem26 (hp : Pair26 a b) :
    ∃ h r : ResidueField V, c.U.map π =
      C (π (c.U.coeff 25))*block (π c.z) 12 13+C h*X^13+C r := by
  let A := c.U.map π-C (π (c.U.coeff 25))*block (π c.z) 12 13
  have hd : A.natDegree≤25 := by
    have hs : a+b=26 := by unfold Pair26 at hp;omega
    have ht := c.degU (by omega)
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_map_le.trans (by omega)) ((natDegree_C_mul_le _ _).trans ?_)
    rw [block_deg]
  have he : derivative A=0 := by
    rw [show A=c.U.map π-C (π (c.U.coeff 25))*block (π c.z) 12 13 from rfl,map_sub,
      c.rem_deriv26 hp,correction_deriv,sub_eq_zero]
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rcases c.balanced_constraint with h|h
      · simp [h]
      · rw [h]
        simp only [block,map_zero,add_zero,sub_zero,← pow_add]
  refine ⟨A.coeff 13,A.coeff 0,?_⟩
  rw [add_assoc,← sparse25 hd he]
  exact (add_sub_cancel _ _).symm

end LocalData
end MF01.LastGate
