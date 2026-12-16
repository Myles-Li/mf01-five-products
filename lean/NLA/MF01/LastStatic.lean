import NLA.MF01.LastDegree

/-! When the differential polynomial vanishes, all discrepancies of
weight 19 through 35 except the single Frobenius direction are fixed. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

lemma flat_support {Y : F[X]} (hd : derivative Y=0) {i : ℕ} (hi : ¬13∣ i) :
    Y.coeff i=0 := by
  cases i with
  | zero => exact (hi (dvd_zero _)).elim
  | succ i =>
    have hc : (derivative Y).coeff i=0 := by rw [hd,coeff_zero]
    rw [coeff_derivative,← Nat.cast_succ] at hc
    exact (mul_eq_zero.mp hc).resolve_right (fun hz => hi ((CharP.cast_eq_zero_iff F 13 _).mp hz))

lemma static_unit {Y U : F[X]} (hu : U.coeff 0=1) (du : U.natDegree≤9)
    (hy : Y.natDegree≤35) (hs : X^19∣Y) (hd : derivative (Y*U^12)=0) :
    ∃ k : F, Y=C k*X^26*U := by
  let k := (Y*U^12).coeff 26
  have hf : derivative (U^13)=0 := by
    rw [derivative_pow,CharP.cast_eq_zero F 13,map_zero,zero_mul,zero_mul]
  have hv : derivative (C k*X^26*U^13)=0 := by
    rw [derivative_mul,hf,derivative_mul,derivative_C,derivative_X_pow,
      (CharP.cast_eq_zero_iff F 13 26).mpr (by decide),map_zero]
    ring
  have hz : X^36∣(Y-C k*X^26*U)*U^12 := by
    rw [sub_mul,mul_assoc (C k*X^26),← pow_succ',X_pow_dvd_iff]
    intro i hi
    by_cases hlo : i<19
    · exact X_pow_dvd_iff.mp
        (dvd_sub (dvd_mul_of_dvd_left hs _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by decide : 19≤26)) _) _)) i hlo
    by_cases he : i=26
    · subst i
      rw [coeff_sub,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
        coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hu,one_pow,mul_one]
      exact sub_self _
    have hn : ¬13∣ i := by omega
    rw [coeff_sub,flat_support hd hn,flat_support hv hn,sub_zero]
  have hc : IsCoprime X U := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,hu]
    exact one_ne_zero
  have hq : X^36 ∣ Y-C k*X^26*U := hc.pow.dvd_of_dvd_mul_right hz
  have hl : (Y-C k*X^26*U).natDegree≤35 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le hy ?_
    rw [mul_assoc]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le (natDegree_X_pow 26).le du)
  refine ⟨k,sub_eq_zero.mp ?_⟩
  ext i
  rw [coeff_zero]
  by_cases h : i<36
  · exact X_pow_dvd_iff.mp hq i h
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma static_factor {U W A Z : F[X]} (h : ContactFlow U W A Z)
    (hu : U.natDegree≤9) (ha : A.natDegree≤26)
    (he : relative U W=0) : ∃ k : F, W^2=(A+C k*X^26)*U := by
  have hy : (W^2-A*U).natDegree≤35 := by
    rw [sq]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le_of_le h.deg h.deg).trans (by decide))
        (natDegree_mul_le_of_le ha hu))
  have hd : derivative ((W^2-A*U)*U^12)=0 := by
    have hz : (13:F[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
    rw [derivative_mul,map_sub,derivative_mul,h.flat,derivative_pow,derivative_pow]
    norm_num only [Nat.cast_ofNat,map_ofNat,show 2-1=1 by decide,pow_one,show 12-1=11 by decide]
    unfold relative at he
    linear_combination W*U^11*he+(W^2-A*U)*U^11*derivative U*hz
  obtain ⟨k,hk⟩ := static_unit h.u hu hy ⟨Z,by rw [h.sqr,add_sub_cancel_left]⟩ hd
  exact ⟨k,by rw [add_mul,sub_eq_iff_eq_add.mp hk,add_comm]⟩

end MF01.LastGate
