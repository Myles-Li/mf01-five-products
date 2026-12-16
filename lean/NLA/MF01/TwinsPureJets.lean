import NLA.MF01.TwinsPureScale

/-! Read only the six positive coefficients needed for projection.
The endpoint value drops out. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {J B : F[X]} {a b u : F}

lemma fine_left (h : X^4∣J-C a*(10-X-X^2+9*X^3)*(X-1)^16) :
    J.coeff 1=8*a ∧ J.coeff 2=6*a ∧ J.coeff 3=12*a := by
  have he (i : ℕ) (hi : i<4) := coeff_dvd_sub h hi
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have hv : (X-1:F[X])=X+C (-1) := by simp [sub_eq_add_neg]
  simp only [hv,mul_assoc,coeff_C_mul,conv_n (10-X-X^2+9*X^3),
    Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,coeff_sub,
    coeff_X_add_C_pow] at h1 h2 h3
  have hp : (10:F[X])=C 10 := (map_ofNat C 10).symm
  have hq : (9:F[X])=C 9 := (map_ofNat C 9).symm
  simp only [hp,hq,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at h1 h2 h3
  norm_num [Nat.choose] at h1 h2 h3
  have hc := Outer.thirteen (R:=F)
  refine ⟨?_,?_,?_⟩
  · linear_combination h1-13*a*hc
  · linear_combination h2+93*a*hc
  linear_combination h3-439*a*hc

omit [CharP F 13] in
lemma fine_right (h : (X-1)^4∣J+C u-C b*(X-1)^3*X^16) :
    (taylor 1 J).coeff 1=0 ∧ (taylor 1 J).coeff 2=0 ∧ (taylor 1 J).coeff 3=b := by
  have he := Local.shift.mp h
  rw [map_sub,map_add,taylor_C,taylor_mul,taylor_mul,taylor_C,taylor_pow,map_sub,taylor_X,
    taylor_one,map_one,add_sub_cancel_right,taylor_pow,taylor_X,mul_assoc] at he
  have h1 := coeff_dvd_sub he (by decide : 1<4)
  have h2 := coeff_dvd_sub he (by decide : 2<4)
  have h3 := coeff_dvd_sub he (by decide : 3<4)
  have hz (i : ℕ) (hi : i<3) : (X^3*(X+C 1:F[X])^16).coeff i=0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi
  simp only [coeff_add,coeff_C_mul,coeff_C,hz 1 (by decide),hz 2 (by decide),
    coeff_X_pow_mul _ 3 0,coeff_zero_eq_eval_zero] at h1 h2 h3
  exact ⟨by simpa using h1,by simpa using h2,by simpa using h3⟩

end MF01.LastGate.ContactLift.Ends.Twins
