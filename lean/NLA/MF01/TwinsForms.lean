import NLA.MF01.TwinsCompare

/-! The skew condition eliminates the endpoint-value direction
when the upper errors vanish to order six on both sides. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {A : F[X]} {u : F}

lemma ends_form [CharP F 13] (ha : A.natDegree≤12) (hl : X^6∣A)
    (hr : (X-1)^6∣A+C u) :
    ∃ z w, A+C u*X^13=C z*(X^7*(X-1)^6)+C w*(X^6*(X-1)^6) := by
  have h : X^6*(X-1)^6∣A+C u*X^13 := by
    apply coprime01.pow.mul_dvd
    · exact dvd_add hl (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
    have hy : (X-1:F[X])^6∣X^13-1 := by rw [← frob13];exact pow_dvd_pow _ (by decide)
    convert dvd_add hr (dvd_mul_of_dvd_right hy (C u)) using 1
    ring
  obtain ⟨W,hW⟩ := h
  have hn : W.natDegree≤1 := by
    by_cases h0 : W=0
    · simp [h0]
    have hd : (A+C u*X^13).natDegree≤13 :=
      natDegree_add_le_of_degree_le (ha.trans (by decide)) (natDegree_C_mul_X_pow_le _ _)
    have hm := (monic_X (R:=F)).pow 6
    have hm' := (Triple.y_monic F).pow 6
    rw [hW,(hm.mul hm').natDegree_mul' h0,hm.natDegree_mul hm',natDegree_X_pow,deg_right] at hd
    omega
  refine ⟨W.coeff 1,W.coeff 0,?_⟩
  rw [hW]
  conv => lhs;rhs;rw [eq_X_add_C_of_natDegree_le_one hn]
  ring

lemma upper_form [CharP F 13] (hd : A.natDegree≤12) (hl : X^6∣A)
    (hr : (X-1)^6∣A+C u) (hs : A.coeff 11= -6*A.coeff 12) :
    u=0 ∧ ∃ a, A=C a*(X^6*(X-1)^6) := by
  obtain ⟨z,w,h⟩ := ends_form hd hl hr
  have he (i : ℕ) := congrArg (fun p : F[X] => p.coeff i) h
  have h1 := he 13
  have h2 := he 12
  have h3 := he 11
  have hh : ((X-1:F[X])^6).coeff 7=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [deg_right];decide)
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 12<13)),
    coeff_C_mul_X_pow,if_pos rfl,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul _ 7 6,coeff_X_pow_mul _ 6 7,hh,zero_add,mul_zero,add_zero,
    show ((X-1:F[X])^6).coeff 6=1 by
      have ht := ((Triple.y_monic F).pow 6).coeff_natDegree
      rwa [deg_right] at ht,mul_one] at h1
  rw [coeff_add,coeff_C_mul_X_pow,if_neg (by decide : (12:ℕ)≠13),add_zero,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_X_pow_mul _ 7 5,coeff_X_pow_mul _ 6 6] at h2
  rw [coeff_add,coeff_C_mul_X_pow,if_neg (by decide : (11:ℕ)≠13),add_zero,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_X_pow_mul _ 7 4,coeff_X_pow_mul _ 6 5] at h3
  have hY : (X-1:F[X])=X+C (-1) := by simp [sub_eq_add_neg]
  simp only [hY,coeff_X_add_C_pow] at h2 h3
  norm_num [Nat.choose] at h2 h3
  have hz : z=0 := by
    have h21 : (21:F)≠0 := by
      exact_mod_cast (show ((21:ℕ):F)≠0 from fun he => (by decide : ¬13∣21)
        ((CharP.cast_eq_zero_iff _ 13 21).mp he))
    apply mul_left_cancel₀ h21
    linear_combination h3+6*h2-hs
  have hu := h1.trans hz
  exact ⟨hu,w,by simpa only [hu,hz,map_zero,zero_mul,add_zero,zero_add] using h⟩

lemma lower_form (hd : A.natDegree≤6) (hl : X^3∣A) (hr : (X-1)^3∣A) :
    ∃ b, A=C b*(X^3*(X-1)^3) := by
  obtain ⟨W,hW⟩ := coprime01.pow.mul_dvd hl hr
  have hn : W.natDegree≤0 := by
    by_cases h0 : W=0
    · simp [h0]
    have hm := (monic_X (R:=F)).pow 3
    have hm' := (Triple.y_monic F).pow 3
    rw [hW,(hm.mul hm').natDegree_mul' h0,hm.natDegree_mul hm',natDegree_X_pow,deg_right] at hd
    omega
  exact ⟨W.coeff 0,by rw [hW,mul_comm,← eq_C_of_natDegree_le_zero hn]⟩

end MF01.LastGate.ContactLift.Ends.Twins
