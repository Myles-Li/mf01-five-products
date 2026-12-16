import NLA.MF01.TwinsReadJet

/-! The two coefficients of the interpolant at the right endpoint.
The absent seventh coefficient is eliminated before translating. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] [CharP F 13]

lemma right_border (p : F) :
    let Z := taylor 1 (border (4*p) p (3*p))
    Z.coeff 4=9*p ∧ Z.coeff 5=10*p := by
  have hp := Outer.thirteen (R:=F)
  have he : border (4*p) p (3*p)=C (5*p)*X^6+C (6*p)*X^5+C (8*p)*X^4+C (4*p)*X^3 := by
    unfold border
    rw [show 4*p+p+20*(3*p)=0 by linear_combination 5*p*hp,
      show -4*(4*p)-3*p-70*(3*p)=5*p by linear_combination -18*p*hp,
      show 6*(4*p)+3*p+84*(3*p)=6*p by linear_combination 21*p*hp,
      show -4*(4*p)-p-35*(3*p)=8*p by linear_combination -10*p*hp,map_zero,zero_mul,zero_add]
  simp only [he,map_add,taylor_mul,taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,
    coeff_X_add_C_pow]
  norm_num [Nat.choose]
  exact ⟨by linear_combination 8*p*hp,by linear_combination 2*p*hp⟩

omit [CharP F 13] in
lemma right_sums (x : F) :
    let A := C (x^13)*(X^3+X^5)
    let M := C (10*x)*((X+1)^4*X^3)
    let L := C (4*x^12)*(X^2*((X+1)^2+4))
    let D := A*(X+1)^16-M*L
    D.coeff 4=16*x^13 ∧ D.coeff 5= -79*x^13 := by
  let Y : F[X] := X+1
  have hh : C (10*x)*(Y^4*X^3)*(C (4*x^12)*(X^2*(Y^2+4)))=
      X^5*(C (40*x^13)*Y^4*(Y^2+4)) := by
    simp only [map_ofNat,map_mul,map_pow];ring
  have he : C (x^13)*(X^3+X^5)*Y^16=X^3*(C (x^13)*Y^16)+X^5*(C (x^13)*Y^16) := by ring
  have h0 (W : F[X]) : (X^5*W).coeff 4=0 := X_pow_dvd_iff.mp (dvd_mul_right _ W) _ (by decide)
  dsimp only
  rw [hh,he]
  simp only [coeff_sub,coeff_add,h0,coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 5 0,coeff_C_mul]
  have hz : Y=X+C 1 := by unfold Y;rw [map_one]
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  simp only [hz,coeff_X_add_C_pow,eval_mul,eval_pow,eval_C,eval_add,eval_X]
  norm_num [Nat.choose]
  constructor <;> ring

end MF01.LastGate.ContactLift.Ends.Twins
