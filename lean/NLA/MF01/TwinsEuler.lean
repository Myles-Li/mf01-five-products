import NLA.MF01.TwinsLine

/-! An integral differential identity for the right octic P.
Its square is X^14 times a quadratic plus an error of degree at
most seven. Differentiate before reducing or dividing by the scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {P U : R[X]} {a b : R}

noncomputable def defect (a b : R) (U : R[X]) :=
  derivative U*X*quadBase a b-U*(14*quadBase a b+derivative (quadBase a b)*X)

lemma defect_dvd (he : P^2=X^14*quadBase a b+U) : P∣defect a b U := by
  let D := quadBase a b
  refine ⟨2*derivative P*X*D-P*(14*D+derivative D*X),?_⟩
  have hu : U=P^2-X^14*D := by unfold D;linear_combination -he
  rw [hu]
  change derivative (P^2-X^14*D)*X*D-(P^2-X^14*D)*(14*D+derivative D*X)=_
  simp only [map_sub,derivative_mul,derivative_pow,derivative_X,Nat.cast_ofNat,Nat.reduceSub,map_ofNat]
  ring

lemma degree_weight (U : R[X]) (n : ℕ) : (derivative U*X).coeff n=n*U.coeff n := by
  cases n with
  | zero => rw [coeff_mul_X_zero,Nat.cast_zero,zero_mul]
  | succ n => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

lemma defect_row (a b : R) (U : R[X]) (i : ℕ) :
    (defect a b U).coeff (i+2)=
      ((i:R)-16)*U.coeff i+((i:R)-14)*a*U.coeff (i+1)+
      ((i:R)-12)*b*U.coeff (i+2) := by
  have hd : derivative (quadBase a b)*X=2*X^2+C a*X := by
    simp only [quadBase,map_add,derivative_mul,derivative_pow,derivative_X,
      derivative_C,Nat.cast_ofNat,Nat.reduceSub,map_ofNat];ring
  have he : defect a b U=derivative U*X*X^2+derivative U*X*C a*X+derivative U*X*C b-
      (U*C 16*X^2+U*C (15*a)*X+U*C (14*b)) := by
    rw [defect,hd,quadBase]
    simp only [map_mul,map_ofNat];ring
  rw [he]
  simp only [coeff_sub,coeff_add,coeff_mul_X_pow _ 2 i,coeff_mul_X,coeff_mul_C,
    degree_weight,coeff_derivative,Nat.cast_succ]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
