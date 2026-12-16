import NLA.MF01.JetSquareLinear19

open Polynomial
namespace MF01.Hermite19.Jets

variable {F : Type*} [Field F]

lemma tangent_form {v : F[X]} (hv : v.natDegree≤2) (h0 : v.coeff 0=0) :
    v=C (v.coeff 1)*X+C (v.coeff 2)*X^2 := by
  ext i
  rw [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow]
  by_cases hi : i≤2
  · have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [h0]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),add_zero]

lemma tangent_product (D : F[X]) (x y : F) (n : ℕ) :
    (D*(C x*X+C y*X^2)).coeff (n+2)=x*D.coeff (n+1)+y*D.coeff n := by
  rw [mul_add,← mul_assoc,← mul_assoc,coeff_add,coeff_mul_X,coeff_mul_X_pow,coeff_mul_C,
    coeff_mul_C,mul_comm x,mul_comm y]

lemma even_ninth : (((1:F[X])+X^2)^9).coeff 8=126 := by
  have he : ((1:F[X])+X^2)^9 = 1+C 9*X^2+C 36*X^4+C 84*X^6+C 126*X^8+
      C 126*X^10+C 84*X^12+C 36*X^14+C 9*X^16+X^18 := by
    simp only [map_ofNat];ring
  rw [he]
  norm_num [coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_one]

lemma regular_even [CharP F 19] : RegularSquare (1+X^2:F[X]) 2 := by
  intro v hv h0 h2 h9
  have he := tangent_form hv h0
  rw [he,tangent_product _ _ _ 0] at h2
  norm_num [coeff_add,coeff_X_pow,coeff_one] at h2
  rw [he,tangent_product _ _ _ 7,h2,zero_mul,add_zero,even_ninth] at h9
  have h1 := (mul_eq_zero.mp h9).resolve_right
    (show (126:F)≠0 by exact_mod_cast cast19_ne (F:=F) 126 (by decide))
  rw [he,h1,h2,map_zero,zero_mul,zero_mul,add_zero]

lemma regular_odd {D : F[X]} (h0 : D.coeff 0=1) (h7 : (D^9).coeff 7≠0) :
    RegularSquare D 1 := by
  intro v hv hz h1 h9
  have he := tangent_form hv hz
  rw [he,mul_add,← mul_assoc,← mul_assoc,coeff_add,coeff_mul_X,
    JetRadix.high_shift _ (by decide),add_zero,coeff_mul_C,h0,one_mul] at h1
  rw [he,tangent_product _ _ _ 7,h1,zero_mul,zero_add] at h9
  have h2 := (mul_eq_zero.mp h9).resolve_right h7
  rw [he,h1,h2,map_zero,zero_mul,zero_mul,add_zero]

end MF01.Hermite19.Jets
