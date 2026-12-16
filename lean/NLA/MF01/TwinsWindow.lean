import NLA.MF01.TwinsGlobalZoom

/-! All high local rows of the same contact congruence. The fourth
and fifth rows will determine the two low coefficients of the quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [CommRing R] [IsDomain R]
variable {B I Z S A D : R[X]} {t : R} {k : ℕ}

structure Window (k : ℕ) (t : R) (S B I Z A D : R[X]) : Prop where
  live : t≠0
  top : S.comp (C t*X)=C (t^8)*A
  bot : B.comp (C t*X)=C (t^4)*D
  contact : X^k∣S^2-C (t^10)*(B*I+C (t^3)*Z)

lemma Window.row (h : Window k t S B I Z A D) (i : ℕ) (hi : 1 ≤ i) (hk : i<k) :
    (D*I.comp (C t*X)).coeff i+t^(i-1)*Z.coeff i=t^2*(A^2).coeff i := by
  have he := X_pow_dvd_iff.mp h.contact _ hk
  rw [coeff_sub,sub_eq_zero] at he
  have hu := congrArg (fun a => a*t^i) he
  rw [← comp_C_mul_X_coeff,← comp_C_mul_X_coeff,pow_comp,h.top,mul_pow,← map_pow,
    mul_comp,C_comp,add_comp,mul_comp,h.bot,mul_assoc,mul_comp,C_comp,coeff_C_mul,
    coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,comp_C_mul_X_coeff] at hu
  apply mul_left_cancel₀ (pow_ne_zero 14 h.live)
  rw [mul_add,← mul_assoc (t^14) _ (Z.coeff i),← pow_add,
    show 14+(i-1)=13+i by omega,pow_add]
  linear_combination -hu

omit [IsDomain R] in
lemma Window.tail (t : R) (I : R[X]) :
    ∃ F : R[X], I.comp (C t*X)=C (I.coeff 0)+C (t*I.coeff 1)*X+
      C (t^2)*(X^2*F.comp (C t*X)) ∧ F.coeff 0=I.coeff 2 := by
  have hh : X^2∣I-C (I.coeff 0)-C (I.coeff 1)*X := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> simp [coeff_C]
  obtain ⟨F,hF⟩ := hh
  have he : I=C (I.coeff 0)+C (I.coeff 1)*X+X^2*F := by linear_combination hF
  refine ⟨F,?_,?_⟩
  · have ha := congrArg (fun Q : R[X] => Q.comp (C t*X)) he
    simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp] at ha
    rw [ha,map_mul,map_pow];ring
  have hu := congrArg (fun Q : R[X] => Q.coeff 2) hF
  rw [coeff_sub,coeff_sub,coeff_X_pow_mul _ 2 0] at hu
  simpa [coeff_C] using hu.symm

end MF01.LastGate.ContactLift.Ends.Twins
