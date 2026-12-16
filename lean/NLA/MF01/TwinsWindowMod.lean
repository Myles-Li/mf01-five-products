import NLA.MF01.TwinsNested

/-! Retain the scaled product and contact rows over any quotient ring
in which the first scale vanishes. No primality of this ideal is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {R : Type*} [CommRing R]

variable {P Q U W A K : V[X]} {t : V} {n m : ℕ}

lemma shrink_mod {φ : V →+* R} (ht : φ t=0) (Q : V[X]) :
    (Q.comp (C t*X)).map φ=C ((Q.map φ).eval 0) := by
  ext i
  rw [coeff_map,comp_C_mul_X_coeff,map_mul,map_pow,ht,coeff_C]
  by_cases hi : i=0
  · rw [if_pos hi,hi,pow_zero,mul_one,← coeff_map,coeff_zero_eq_eval_zero]
  rw [if_neg hi,zero_pow hi,mul_zero]

lemma zoom_mod {φ : V →+* R} (ht : φ t=0) (hm : 0<m) (h : Fits t n P U)
    (hq : (Q.map φ).eval 0=1) (he : A-P*Q=C (t^(n+m))*K) :
    ∃ D : V[X], A.comp (C t*X)=C (t^n)*D ∧ D.map φ=U.map φ := by
  refine ⟨U*Q.comp (C t*X)+C (t^m)*K.comp (C t*X),?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp h,
      pow_add,map_mul];ring
  rw [Polynomial.map_add,Polynomial.map_mul,shrink_mod ht,hq,map_one,mul_one,
    Polynomial.map_mul,Polynomial.map_C,map_pow,ht,zero_pow hm.ne',map_zero,zero_mul,add_zero]

section
variable {S B I Z A D : V[X]} {k : ℕ} {t x y : V}

lemma Window.row_mod {φ : V →+* R} (h : Window k t S B I Z A D) (ht : φ t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y)
    (i : ℕ) (hi : 2 ≤ i) (hk : i+2<k) :
    ((A.map φ)^2).coeff (i+2)=(D.map φ).coeff (i+2)*φ x+
      (D.map φ).coeff (i+1)*φ y+(D.map φ).coeff i*φ (I.coeff 2) := by
  obtain ⟨F,hF,hF0⟩ := Window.tail t I
  let W := C x+C y*X+X^2*F.comp (C t*X)
  have hw : I.comp (C t*X)=C (t^2)*W := by
    rw [hF,hx,hy];unfold W;simp only [map_mul,map_pow];ring
  have he := h.row (i+2) (by omega) hk
  rw [hw,mul_left_comm,coeff_C_mul,show i+2-1=2+(i-1) by omega,pow_add,
    mul_assoc,← mul_add] at he
  have hr := congrArg φ (mul_left_cancel₀ (pow_ne_zero 2 h.live) he).symm
  rw [map_add,map_mul,map_pow,ht,zero_pow (by omega : i-1≠0),zero_mul,add_zero,
    ← coeff_map,← coeff_map,Polynomial.map_pow,Polynomial.map_mul] at hr
  have hu : W.map φ=C (φ x)+C (φ y)*X+X^2*C (φ (I.coeff 2)) := by
    unfold W
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
      Polynomial.map_X,shrink_mod ht,← coeff_zero_eq_eval_zero,coeff_map,hF0]
  rw [hr,hu,mul_add,mul_add,← mul_assoc (D.map φ) (C (φ y)),← mul_assoc _ (X^2),
    coeff_add,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_mul_C,coeff_mul_X_pow]

end

end MF01.LastGate.ContactLift.Ends.Twins
