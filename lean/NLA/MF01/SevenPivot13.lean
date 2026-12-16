import NLA.MF01.LastLinear

/-! The ninth high row is affine separately and jointly in positions
five to seven. If all three pivots vanish, the low part is a cube. -/
open Polynomial
namespace MF01.Seven
open LastGate
variable {F : Type*} [Field F] {U : F[X]}

def Pivot (U : F[X]) (m : ℕ) : Prop :=
  5≤m ∧ m≤7 ∧ (U^9).coeff (9-m)≠0

def Critical (U : F[X]) : Prop :=
  (U^9).coeff 2=0 ∧ (U^9).coeff 3=0 ∧ (U^9).coeff 4=0

lemma pivot_or_critical (U : F[X]) : (∃ m, Pivot U m) ∨ Critical U := by
  by_cases h : Critical U
  · exact .inr h
  unfold Critical at h
  by_cases h2 : (U^9).coeff 2=0
  · by_cases h3 : (U^9).coeff 3=0
    · exact .inl ⟨5,le_rfl,by decide,fun h4 => h ⟨h2,h3,h4⟩⟩
    exact .inl ⟨6,by decide,by decide,h3⟩
  exact .inl ⟨7,by decide,le_rfl,h2⟩

lemma change_nine (U : F[X]) (t : F) {m : ℕ} (hl : 5≤m) (hh : m≤9) :
    ((U+C t*X^m)^10).coeff 9=(U^10).coeff 9+10*(U^9).coeff (9-m)*t := by
  rw [pow_shift_coeff]
  let f := fun i : ℕ => (if m*i≤9 then t^i*(U^(10-i)).coeff (9-m*i) else 0)*
    ((10:ℕ).choose i:F)
  have e : ∑ i ∈ Finset.range 2, f i=∑ i ∈ Finset.range (10+1), f i := by
    apply Finset.sum_subset (Finset.range_mono (by decide : 2≤10+1))
    intro i _ hi
    have h2 : 2 ≤ i := not_lt.mp (fun h => hi (Finset.mem_range.mpr h))
    have h10 : 10≤m*i := Nat.mul_le_mul hl h2
    simp [f,show ¬m*i≤9 by omega]
  rw [← e]
  simp [f,Finset.sum_range_succ,hh]
  ring

variable [CharP F 13]

lemma Pivot.fixes {m : ℕ} (hp : Pivot U m) (hu : (U^10).coeff 9=0) :
    U.coeff m= -(((U+C (-(U.coeff m))*X^m)^10).coeff 9)/(10*(U^9).coeff (9-m)) := by
  have ht : (10:F)≠0 := by
    exact_mod_cast (show ((10:ℕ):F)≠0 from fun h =>
      (by decide : ¬13∣10) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  rw [eq_div_iff (mul_ne_zero ht hp.2.2),change_nine U _ hp.1 (by have := hp.2.1;omega),hu]
  ring

lemma Critical.cube (h : Critical U) (hu : U.coeff 0=1) :
    X^5∣U-(1+C (9*U.coeff 1)*X)^3 := by
  let R := 1+C (9*U.coeff 1)*X
  have ht : (U^9).coeff 1=9*U.coeff 1 := by
    rw [← const_d,derivative_pow,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_C,eval_pow,
      ← coeff_zero_eq_eval_zero,hu,← coeff_zero_eq_eval_zero,const_d]
    norm_num
  have hc : (U^9).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hu,one_pow]
  have hlow : X^5∣U^9-R := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    interval_cases i <;> norm_num [R,coeff_one,coeff_C_mul_X,hc,ht,h.1,h.2.1,h.2.2]
  have ha := dvd_trans hlow (sub_dvd_pow_sub_pow (U^9) R 3)
  have hb : X^5∣U^13-1 := dvd_trans (pow_dvd_pow _ (by decide : 5≤13)) (unit_thirteen hu)
  have hd : X^5 ∣ ((U^13)^2-1)*U := by
    apply dvd_mul_of_dvd_left
    simpa only [one_pow] using dvd_trans hb (sub_dvd_pow_sub_pow (U^13) 1 2)
  have he := dvd_sub ha hd
  convert he using 1
  unfold R
  ring

lemma Critical.shape (h : Critical U) (hu : U.coeff 0=1) (hd : U.natDegree≤7) :
    U=(1+C (9*U.coeff 1)*X)^3+
      C (U.coeff 5)*X^5+C (U.coeff 6)*X^6+C (U.coeff 7)*X^7 := by
  have hh : ((1+C (9*U.coeff 1)*X)^3).natDegree≤3 := by
    rw [natDegree_pow]
    have hl : (1+C (9*U.coeff 1)*X).natDegree≤1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    omega
  ext i
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hi : i<5
  · rw [coeff_dvd_sub (h.cube hu) hi,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega))]
  by_cases hm : i≤7
  · interval_cases i <;> norm_num
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
  simp

end MF01.Seven
