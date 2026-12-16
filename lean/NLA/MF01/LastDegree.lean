import NLA.MF01.LastHead

/-! The degree drop at six is specific to 2·16 − 6 = 26. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

omit [CharP F 13] in
lemma top_product {f g : F[X]} {m n : ℕ} (hf : f.natDegree≤m) (hg : g.natDegree≤n) :
    (f*g).coeff (m+n)=f.coeff m*g.coeff n := by
  have he := congrArg (fun p : F[X] => p.coeff 0) (reflect_mul f g hf hg)
  simpa only [const_product,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero] using he

omit [CharP F 13] in
lemma relative_degree {U W : F[X]} {n : ℕ} (hn : 1≤n)
    (hu : U.natDegree≤n) (hw : W.natDegree≤16) :
    (relative U W).natDegree≤n+15 := by
  rw [relative,mul_assoc]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_ofNat C 2]
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le_of_le hu ((natDegree_derivative_le W).trans (by omega)))
  have hd : (derivative U).natDegree≤n-1 := (natDegree_derivative_le U).trans (by omega)
  exact (natDegree_mul_le_of_le hd hw).trans (by omega)

lemma relative_six {U W : F[X]} (hu : U.natDegree≤6) (hw : W.natDegree≤16) :
    (relative U W).natDegree≤20 := by
  have hd := relative_degree (by decide : 1≤6) hu hw
  have h21 : (relative U W).coeff 21=0 := by
    have hdU : (derivative U).natDegree≤5 := (natDegree_derivative_le U).trans (by omega)
    have hdW : (derivative W).natDegree≤15 := (natDegree_derivative_le W).trans (by omega)
    rw [relative,mul_assoc,← map_ofNat C 2,coeff_sub,coeff_C_mul,
      top_product hu hdW,top_product hdU hw,coeff_derivative,coeff_derivative]
    norm_num
    linear_combination 2*U.coeff 6*W.coeff 16*(zero13 (F:=F))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hh : i=21
  · exact hh.symm ▸ h21
  exact coeff_eq_zero_of_natDegree_lt (by omega)

omit [CharP F 13] in
lemma driver_lim {U W Q : F[X]} {n : ℕ} (he : relative U W=X^18*Q)
    (hl : (relative U W).natDegree≤n+18) : Q.natDegree≤n := by
  by_cases hq : Q=0
  · simp [hq]
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hq,natDegree_X_pow] at hl
  omega

lemma gaps {U W Q : F[X]} (he : relative U W=X^18*Q) (i : ℕ) :
    (U^5*Q).coeff (7+13*i)=0 := by
  have hz : (13:F[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
  have hD : derivative (W*U^6)*2=(U^5*Q)*X^18 := by
    rw [derivative_mul,derivative_pow,show 6-1=5 by decide,Nat.cast_ofNat,map_ofNat]
    unfold relative at he
    linear_combination U^5*he+W*U^5*derivative U*hz
  have hc : ((↑(7+13*i+18:ℕ):F)+1)=0 := by
    push_cast
    linear_combination ((i:F)+2)*(zero13 (F:=F))
  rw [← coeff_mul_X_pow _ 18,← hD,mul_comm,← map_ofNat C 2,coeff_C_mul,
    coeff_derivative,hc,mul_zero,mul_zero]

end MF01.LastGate
