import NLA.MF01.CrossLiftInput

/-! Isolate the exact factor 13 in the two Hermite polynomials.
    This uses no discreteness or ramification hypothesis on the valuation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma factor13 {U : V[X]} (hd : U.natDegree≤26) (h0 : U.coeff 0=0)
    (h13 : 13∣U.coeff 13) (h26 : U.coeff 26=0)
    (he : C (13:V)∣derivative U) : C (13:V)∣U := by
  rw [C_dvd_iff_dvd_coeff] at he ⊢
  intro i
  by_cases hi : 26 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)];exact dvd_zero _
  by_cases h : i=26
  · rw [h,h26];exact dvd_zero _
  by_cases hn : i=13
  · rw [hn];exact h13
  cases i with
  | zero => rw [h0];exact dvd_zero _
  | succ i =>
    have hu : IsUnit ((i:V)+1) := by
      rw [← residue_ne_zero_iff_isUnit,map_add,map_one,map_natCast,← Nat.cast_succ]
      intro hz
      have hh := (CharP.cast_eq_zero_iff (ResidueField V) 13 (i+1)).mp hz
      omega
    obtain ⟨u,hu'⟩ := hu.exists_right_inv
    have hh := he i
    rw [coeff_derivative] at hh
    simpa only [mul_assoc,hu',mul_one] using dvd_mul_of_dvd_left hh u

lemma primitive_corr (z : V) :
    ∃ H : V[X], Balanced.H z=C (z^12)*X^13+C 13*H := by
  let U := Balanced.H z-C (z^12)*X^13
  have hd : U.natDegree≤25 :=
    (natDegree_sub_le _ _).trans (max_le (Balanced.H_bound z)
      ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))
  have hu : C (13:V)∣U := by
    apply factor13 (hd.trans (by decide))
    · rw [show U=_ from rfl,coeff_sub,Balanced.H_zero,coeff_C_mul_X_pow,if_neg (by decide),sub_zero]
    · refine ⟨71*z^12,?_⟩
      rw [show U=_ from rfl,coeff_sub,Balanced.H_middle,coeff_C_mul_X_pow,if_pos rfl]
      ring
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide))
    rw [show U=_ from rfl,map_sub,Balanced.H_deriv,derivative_C_mul,derivative_X_pow,
      Nat.cast_ofNat]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨H,hH⟩ := hu
  exact ⟨H,by rw [←hH];unfold U;ring⟩

lemma block_corr (z : V) :
    ∃ R : V[X], block z 13 13=X^26-C (z^26)+C 13*R ∧
      derivative R=2*X*block z 12 12-2*X^25 := by
  let U := block z 13 13-(X^26-C (z^26))
  have hd : U.natDegree≤26 :=
    (natDegree_sub_le _ _).trans (max_le (block_deg _ _ _).le
      (by rw [natDegree_sub_C,natDegree_X_pow]))
  have hh : derivative U=C 13*(2*X*block z 12 12-2*X^25) := by
    rw [show U=block z 13 13-(X^26-C (z^26)) from rfl,Balanced.block_eq,Balanced.block_eq,map_sub,map_sub,derivative_C,
      derivative_pow,map_sub,derivative_C,derivative_X_pow,derivative_X_pow]
    norm_num only [Nat.cast_ofNat,map_ofNat,Nat.reduceSub,pow_one]
    generalize X^2-C (z^2)=A
    ring
  have hu : C (13:V)∣U := by
    apply factor13 hd
    · rw [show U=block z 13 13-(X^26-C (z^26)) from rfl,Balanced.block_eq,coeff_zero_eq_eval_zero]
      simp only [eval_sub,eval_pow,eval_C,eval_X,zero_pow (by decide : 2≠0),
        zero_pow (by decide : 26≠0),zero_sub]
      ring
    · have ht : block z 13 13=expand V 2 ((X-C (z^2))^13) := by
        rw [Balanced.block_eq,map_pow (expand V 2),map_sub,expand_X,expand_C]
      rw [show U=_ from rfl,coeff_sub,ht,coeff_expand (by decide : 0<2),if_neg (by decide),
        coeff_sub,coeff_X_pow,coeff_C,if_neg (by decide),if_neg (by decide),sub_zero,sub_zero]
      exact dvd_zero _
    · have he := (block_monic z 13 13).coeff_natDegree
      rw [block_deg] at he
      rw [show U=_ from rfl,coeff_sub,he,coeff_sub,coeff_X_pow,if_pos rfl,
        coeff_C,if_neg (by decide),sub_zero,sub_self]
    exact ⟨_,hh⟩
  obtain ⟨R,hR⟩ := hu
  refine ⟨R,by rw [← hR];unfold U;ring,?_⟩
  rw [hR,derivative_C_mul] at hh
  exact mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (13:V)≠0)) hh

end MF01.LastGate.CrossLift
