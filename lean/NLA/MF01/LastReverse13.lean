import NLA.MF01.LastOctic

/-! Small characteristic-13 root identities in reverse order.
All statements only require powers modulo X^20. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

omit [CharP F 13] in
lemma rev_power (n : ℕ) : reflect n (X^n:F[X])=1 := by
  simpa only [map_one,one_mul,revAt_le (le_refl n),Nat.sub_self,pow_zero]
    using (reflect_C_mul_X_pow n n (c:=(1:F)))

lemma rev_universal (d θ : F) {D : F[X]} (hd : D.natDegree=9) :
    reflect 32 (universal d θ D)=
      (1-C (d^13)*X^13)*reflect 9 D+C θ*X^19 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hx : (X^10:F[X]).natDegree≤10 := (natDegree_X_pow _).le
  have hy : ((X-C d)^13).natDegree≤13 := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  rw [universal,reflect_add,reflect_C_mul_X_pow,revAt_le (by decide : 13≤32),
    reflect_mul _ _ (natDegree_mul_le_of_le hx hy) hd.le,reflect_mul _ _ hx hy,
    rev_power,one_mul,sub_pow_char (p:=13),← map_pow,reflect_sub,rev_power,reflect_C]

omit [CharP F 13] in
lemma rev_sq {P S : F[X]} {n m : ℕ} (hs : S.natDegree≤n) (hm : m≤n+n)
    (he : (S^2-P).natDegree≤n+n-m) :
    X^m∣(reflect n S)^2-reflect (n+n) P := by
  rw [sq,← reflect_mul _ _ hs hs,← sq,← reflect_sub,X_pow_dvd_iff]
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma unique_rev {S T : F[X]} {m : ℕ} (hs : S.coeff 0=1) (ht : T.coeff 0=1)
    (he : X^m∣S^2-T^2) : X^m∣S-T := by
  have hc : IsCoprime X (S+T) := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,coeff_add,hs,ht,one_add_one_eq_two]
    exact_mod_cast (show ((2:ℕ):F)≠0 from fun h =>
      (by decide : ¬13∣2) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  rw [sq_sub_sq] at he
  exact hc.pow_left.dvd_of_dvd_mul_left he

lemma frob_start {D : F[X]} (hd : D.coeff 0=1) :
    ∃ R : F[X], D^13 = 1 + C ((D.coeff 1)^13)*X^13+X^26*R := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : X^2∣D-(1+C (D.coeff 1)*X) := by
    rw [X_pow_dvd_iff]
    intro i hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> norm_num [coeff_C_mul_X,coeff_one,hd]
  obtain ⟨Q,hq⟩ := h
  refine ⟨Q^13,?_⟩
  have ht := congrArg (fun P : F[X] => P^13) hq
  rw [sub_pow_char (p:=13),add_pow_char _ _ 13,one_pow,mul_pow,mul_pow,← pow_mul,
    ← map_pow] at ht
  linear_combination ht

end MF01.LastGate
