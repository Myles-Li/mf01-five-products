import NLA.MF01.LastModel26

/-! An integral primitive for the balanced remainder. The index 13
    is handled in characteristic zero before reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {R : Type*} [CommRing R]

lemma block_eq (z : R) (n : ℕ) : block z n n=(X^2-C (z^2))^n := by
  rw [block,← mul_pow,map_pow]
  congr 1
  ring

lemma middle (z : R) : (block z 12 12).coeff 12=924*z^12 := by
  have he : block z 12 12=expand R 2 ((X+C (-(z^2)))^12) := by
    rw [block_eq,map_pow (expand R 2),map_add,expand_X,expand_C,map_neg,sub_eq_add_neg]
  rw [he,coeff_expand (by decide : 0<2),if_pos (by decide),coeff_X_add_C_pow,
    show Nat.choose 12 (12/2)=924 by decide]
  norm_num
  ring

lemma odd_of_deriv [IsDomain R] [CharZero R] {P : R[X]} {z a : R}
    (h : derivative P=block z 12 12*C a) :
    P.comp (-X)+P=C (2*P.coeff 0) := by
  have he : derivative (P.comp (-X)+P)=0 := by
    rw [map_add,derivative_comp,h,map_neg,derivative_X,mul_comp,C_comp,block_eq,
      pow_comp,sub_comp,pow_comp,X_comp,C_comp,neg_sq]
    ring
  have hh : (P.comp (-X)+P).coeff 0=2*P.coeff 0 := by
    rw [coeff_zero_eq_eval_zero,eval_add,eval_comp,eval_neg,eval_X,neg_zero,
      ← coeff_zero_eq_eval_zero,two_mul]
  rw [← hh]
  exact eq_C_of_derivative_eq_zero he

lemma primitive_unique [IsDomain R] [CharZero R] {P Q : R[X]}
    (hp : P.coeff 0=0) (hq : Q.coeff 0=0) (h : derivative P=derivative Q) : P=Q := by
  apply sub_eq_zero.mp
  have he : derivative (P-Q)=0 := by rw [map_sub,h,sub_self]
  rw [eq_C_of_derivative_eq_zero he,coeff_sub,hp,hq,sub_self,map_zero]

variable {K : Type*} [Field K] {V : ValuationSubring K}
  [CharP (ResidueField V) 13]

lemma solve_coeff (z : V) (i : ℕ) : ∃ x : V,
    x*((i:V)+1)=(block z 12 12).coeff i*13 := by
  by_cases h : i=12
  · subst i
    exact ⟨(block z 12 12).coeff 12,by norm_num⟩
  by_cases hi : 24 < i
  · refine ⟨0,?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (by rw [block_deg];omega),zero_mul,zero_mul]
  have hu : IsUnit ((i:V)+1) := by
    rw [← residue_ne_zero_iff_isUnit,map_add,map_one,map_natCast,← Nat.cast_succ]
    intro hn
    have hh := (CharP.cast_eq_zero_iff (ResidueField V) 13 (i+1)).mp hn
    omega
  obtain ⟨x,hx⟩ := hu.exists_left_inv
  exact ⟨(block z 12 12).coeff i*13*x,by rw [mul_assoc,hx,mul_one]⟩

lemma exists_primitive (z : V) : ∃ h : V[X],
    h.coeff 0=0 ∧ h.natDegree≤25 ∧ derivative h=block z 12 12*C 13 := by
  choose x hx using solve_coeff z
  let h : V[X] := ∑ i ∈ Finset.range 25, C (x i)*X^(i+1)
  have hd : h.natDegree≤25 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    exact (natDegree_C_mul_X_pow_le _ _).trans hi
  refine ⟨h,?_,hd,?_⟩
  · simp [h,finsetSum_coeff]
  ext i
  rw [coeff_derivative,coeff_mul_C]
  by_cases hi : i<25
  · rw [← hx]
    congr 1
    rw [show h=_ from rfl,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [coeff_C_mul_X_pow,if_pos rfl]
    intro j _ hn
    rw [coeff_C_mul_X_pow,if_neg (by omega)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i+1),
    coeff_eq_zero_of_natDegree_lt (by rw [block_deg];omega),zero_mul,zero_mul]

noncomputable def H (z : V) := (exists_primitive z).choose

lemma H_zero (z : V) : (H z).coeff 0=0 := (exists_primitive z).choose_spec.1
lemma H_bound (z : V) : (H z).natDegree≤25 := (exists_primitive z).choose_spec.2.1
lemma H_deriv (z : V) : derivative (H z)=block z 12 12*C 13 :=
  (exists_primitive z).choose_spec.2.2

variable [CharZero K]

lemma H_middle (z : V) : (H z).coeff 13=924*z^12 := by
  have he := congrArg (fun p : V[X] => p.coeff 12) (H_deriv z)
  simp only [coeff_derivative,coeff_mul_C,middle] at he
  norm_num at he
  exact he

lemma H_mod (z : V) :
    (H z).map (residue V)=C ((residue V z)^12)*X^13 := by
  have hp : (13:ResidueField V)=0 := char13
  have he : derivative ((H z).map (residue V))=0 := by
    rw [derivative_map,H_deriv,Polynomial.map_mul,map_C,map_ofNat,hp,map_zero,mul_zero]
  have h924 : (924:ResidueField V)=1 := by linear_combination 71*hp
  rw [sparse25 (natDegree_map_le.trans (H_bound z)) he,coeff_map,coeff_map,H_zero,H_middle,
    map_mul,map_pow,map_ofNat,h924,one_mul,map_zero,map_zero,add_zero]

end MF01.LastGate.Balanced
