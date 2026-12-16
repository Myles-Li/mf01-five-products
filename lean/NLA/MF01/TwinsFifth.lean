import NLA.MF01.TwinsRemainder

/-! Four Taylor coefficients at each end kill the value direction.
The next two determine the whole degree-eleven polynomial. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {Z E : F[X]} {w a b : F}

lemma fourth_value [CharP F 13] (hd : E.natDegree≤6) (hx : X^4∣E)
    (hy : (X-1)^4∣E+C w) : w=0 := by
  let L : F[X] := 20*X^3-70*X^2+84*X-35
  have he : E=C w*(X^4*L) := by
    apply Outer.agree ((monic_X.pow 4).mul ((Triple.y_monic F).pow 4)) _
      (hd.trans (by decide : 6≤7))
    · unfold L;compute_degree
    · apply coprime01.pow.mul_dvd
      · exact dvd_sub hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      have h : (X-1)^4∣C w*(X^4*L)+C w :=
        ⟨C w*(1+4*X+10*X^2+20*X^3),by unfold L;ring⟩
      convert dvd_sub hy h using 1;ring
    rw [(monic_X.pow 4).natDegree_mul ((Triple.y_monic F).pow 4),natDegree_X_pow,deg_right]
    decide
  have hh := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<7))
  have hl : L.coeff 3=20 := by
    unfold L;norm_num [coeff_mul_X_pow,coeff_X]
  rw [he,coeff_C_mul,coeff_X_pow_mul _ 4 3,hl] at hh
  have h20 : (20:F)≠0 := by
    exact_mod_cast (show ((20:ℕ):F)≠0 from fun hz => (by decide : ¬13∣20)
      ((CharP.cast_eq_zero_iff _ 13 20).mp hz))
  exact (mul_eq_zero.mp hh).resolve_right h20

lemma Remainder.kill [CharP F 13] (hr : Remainder (X^4*(X-1)^4) Z)
    (hx : X^6∣Z-C a*X^5) (hy : (X-1)^6∣Z+C w-C b*(X-1)^5) : w=0 := by
  obtain ⟨I,E,hI,hE⟩ := hr
  apply fourth_value hE
  · have ht := (pow_dvd_pow _ (by decide : 4≤6)).trans hx
    rw [hI] at ht
    convert dvd_sub ht (dvd_sub
      (dvd_mul_of_dvd_left (dvd_mul_right (X^4) ((X-1)^4)) I)
      (dvd_mul_of_dvd_right (pow_dvd_pow X (by decide : 4≤5)) (C a))) using 1
    ring
  have ht := (pow_dvd_pow _ (by decide : 4≤6)).trans hy
  rw [hI] at ht
  convert dvd_sub ht (dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_left ((X-1)^4) (X^4)) I)
    (dvd_mul_of_dvd_right (pow_dvd_pow (X-1) (by decide : 4≤5)) (C b))) using 1
  ring

lemma fifth_shape (hd : Z.natDegree≤11) (hx : X^6∣Z-C a*X^5)
    (hy : (X-1)^6∣Z-C b*(X-1)^5) :
    Z=C a*(X^5*(X-1)^6)+C b*(X^6*(X-1)^5) ∧ Z.coeff 11=a+b := by
  have he : Z=C a*(X^5*(X-1)^6)+C b*(X^6*(X-1)^5) := by
    apply Outer.agree ((monic_X.pow 6).mul ((Triple.y_monic F).pow 6)) _ hd
    · compute_degree
    · apply coprime01.pow.mul_dvd
      · have h1 : X∣(X-1:F[X])^6-1 := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp;ring
        obtain ⟨M,hM⟩ := h1
        obtain ⟨N,hN⟩ := hx
        exact ⟨N-C a*M-C b*(X-1)^5,by linear_combination hN-C a*X^5*hM⟩
      have h1 : (X-1:F[X])∣X^6-1 := by
        rw [← map_one (C : F →+* F[X]),dvd_iff_isRoot,IsRoot];simp
      obtain ⟨M,hM⟩ := h1
      obtain ⟨N,hN⟩ := hy
      exact ⟨N-C b*M-C a*X^5,by linear_combination hN-C b*(X-1)^5*hM⟩
    rw [(monic_X.pow 6).natDegree_mul ((Triple.y_monic F).pow 6),natDegree_X_pow,deg_right]
    decide
  have h5 := ((Triple.y_monic F).pow 5).coeff_natDegree
  have h6 := ((Triple.y_monic F).pow 6).coeff_natDegree
  rw [deg_right] at h5 h6
  refine ⟨he,?_⟩
  rw [he,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul _ 5 6,coeff_X_pow_mul _ 6 5,
    h5,h6,mul_one,mul_one]

end MF01.LastGate.ContactLift.Ends.Twins
