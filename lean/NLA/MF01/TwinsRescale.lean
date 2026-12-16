import NLA.MF01.TwinsCatalog

/-! Division by a monic polynomial commutes with the weighted change
of variable on the remainder. No inverse of the scale is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [CommRing R] [IsDomain R]
variable {U W T A : R[X]} {t : R} {n m : ℕ}

lemma stretch_monic (h : Fits t n U W) : W.Monic ∧ W.natDegree=n := by
  have hn := natDegree_eq_of_le_of_coeff_ne_zero h.degree (h.top.trans_ne one_ne_zero)
  exact ⟨by rw [Monic,leadingCoeff,hn,h.top],hn⟩

omit [IsDomain R] in
lemma fit_comp (h : Fits t n U W) :
    U.comp (C t*X)=C (t^n)*W := by
  ext i
  rw [comp_C_mul_X_coeff,h.coeff,coeff_C_mul]
  by_cases hi : i≤n
  · rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi,mul_comm]
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (lt_of_not_ge hi)),zero_mul,zero_mul,
    mul_zero]

lemma stretch_rem (ht : t≠0) (hu : U.Monic) (hd : U.natDegree=n+1)
    (hw : Fits t (n+1) U W) (hc : T.comp (C t*X)=C (t^m)*A) :
    (T%ₘU).comp (C t*X)=C (t^m)*(A%ₘW) := by
  obtain ⟨hm,hn⟩ := stretch_monic hw
  have hu1 : U≠1 := by intro h;rw [h,natDegree_one] at hd;omega
  have hw1 : W≠1 := by intro h;rw [h,natDegree_one] at hn;omega
  apply Outer.agree (n:=n) hm (by omega)
  · rw [natDegree_comp,natDegree_C_mul ht,natDegree_X,mul_one]
    have he := natDegree_modByMonic_lt T hu hu1
    omega
  · apply (natDegree_C_mul_le _ _).trans
    have he := natDegree_modByMonic_lt A hm hw1
    omega
  rw [modByMonic_eq_sub_mul_div,sub_comp,mul_comp,fit_comp hw,hc,modByMonic_eq_sub_mul_div]
  exact ⟨C (t^m)*(A/ₘW)-C (t^(n+1))*(T/ₘU).comp (C t*X),by ring⟩

lemma stretch_read (ht : t≠0) (hu : U.Monic) (hd : U.natDegree=n+1)
    (hw : Fits t (n+1) U W) (hc : T.comp (C t*X)=C (t^m)*A)
    (i : ℕ) (hi : i≤m) : (T%ₘU).coeff i=t^(m-i)*(A%ₘW).coeff i := by
  have he := congrArg (fun Q : R[X] => Q.coeff i) (stretch_rem ht hu hd hw hc)
  rw [comp_C_mul_X_coeff,coeff_C_mul] at he
  apply mul_right_cancel₀ (pow_ne_zero i ht)
  rw [he,mul_right_comm,← pow_add,Nat.sub_add_cancel hi]

end MF01.LastGate.ContactLift.Ends.Twins
