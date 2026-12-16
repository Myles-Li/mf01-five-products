import NLA.MF01.CrossLiftNoConstant

/-! The two differential identities used when the cubic has a simple
    zero at the origin. The weight k is 2 for S and 4 for B. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {R : Type*} [CommRing R]

noncomputable def br (k : R) (A P : R[X]) := A*derivative P-C k*derivative A*P

namespace Br
variable (k : R) (A P Q : R[X])

lemma add : br k A (P+Q)=br k A P+br k A Q := by
  unfold br
  rw [map_add]
  ring

lemma sub : br k A (P-Q)=br k A P-br k A Q := by
  unfold br
  rw [map_sub]
  ring

lemma scale (c : R) : br k A (C c*P)=C c*br k A P := by
  unfold br
  rw [derivative_C_mul]
  ring

lemma shift (n : ℕ) : br k A (X^n*P)=X^n*br k A P+C (n:R)*(X^(n-1)*(A*P)) := by
  unfold br
  rw [derivative_mul,derivative_X_pow]
  simp only [map_natCast]
  ring

lemma power (n : ℕ) :
    br k A (X^n)=C (n:R)*(X^(n-1)*A)-C k*(X^n*derivative A) := by
  unfold br
  rw [derivative_X_pow,map_natCast]
  ring

lemma map {T : Type*} [CommRing T] (φ : R →+* T) :
    (br k A P).map φ=br (φ k) (A.map φ) (P.map φ) := by
  simp only [br,Polynomial.map_sub,Polynomial.map_mul,map_C,derivative_map]

lemma degree {n m : ℕ} (hA : A.natDegree≤n) (hP : P.natDegree≤m) :
    (br k A P).natDegree≤n+m := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le_of_le hA ((natDegree_derivative_le _).trans (by omega)))
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_derivative_le _).trans (by omega))) hP)

lemma degree' {n m : ℕ} (hA : A.natDegree≤n+1) (hP : P.natDegree≤m+1) :
    (br k A P).natDegree≤n+m+1 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ?_
  · exact (natDegree_mul_le_of_le hA
      ((natDegree_derivative_le _).trans (by omega : P.natDegree-1≤m))).trans (by omega)
  exact (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
    ((natDegree_derivative_le _).trans (by omega : A.natDegree-1≤n))) hP).trans (by omega)

lemma first : br 2 A (A^2)=0 := by
  unfold br
  rw [sq,derivative_mul,map_ofNat]
  ring

lemma second : br 4 A (P^2)=C 2*P*(C 2*derivative A*(A^2-P)-A*derivative (A^2-P)) := by
  unfold br
  rw [sq,sq,map_sub,derivative_mul,derivative_mul,map_ofNat,map_ofNat]
  ring

variable [CharP R 13]
lemma left_shift : br k (X^13*A) P=X^13*br k A P := by
  unfold br
  rw [derivative_mul,derivative_X_pow,Nat.cast_ofNat,show (13:R)=0 by
    exact_mod_cast CharP.cast_eq_zero R 13,map_zero]
  ring

lemma right_shift : br k A (X^13*P)=X^13*br k A P := by
  rw [shift,CharP.cast_eq_zero,map_zero,zero_mul,add_zero]

end Br
end MF01.LastGate.CrossLift
