import NLA.MF01.SquareScale

/-! Restrictions on the error after factoring the endpoint of order 21. -/
open Polynomial
namespace MF01.Sep7
open SquareError

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 7]
  {D Q W : R[X]} {d : R} {k n : ℕ}

lemma support (π : R →+* F) (h : Approx (X^21*D) Q n)
    (hQ : Q.map π = X^n) (hD : D.map π = X^k)
    (hd : d ≠ 0) (hw : Q^2-X^21*D = C d*W)
    (i : ℕ) (hi : n ≤ i ∨ (i+k < n ∧ i ≤ 21+k ∧ ¬ 7 ∣ (21+k-i))) :
    (W.map π).coeff i = 0 := by
  rcases hi with hi|⟨hi,hl,hn⟩
  · have he := h.low i hi
    rw [hw,coeff_C_mul] at he
    rw [coeff_map,(mul_eq_zero.mp he).resolve_left hd,map_zero]
  have he := restricted π h.deg h.top hd hw hQ hD i hi
  refine (mul_eq_zero.mp he).resolve_left ?_
  intro hz
  apply hn
  apply (CharP.cast_eq_zero_iff F 7 _).mp
  rw [Nat.cast_sub hl,Nat.cast_add,← sub_eq_zero.mp hz,sub_self]

lemma triple_support (π : R →+* F) (h : Approx (X^21*D) Q 12)
    (hQ : Q.map π = X^12) (hD : D.map π = X^3)
    (hd : d ≠ 0) (hw : Q^2-X^21*D = C d*W) :
    ∃ a b c e : F, W.map π = C a*X^11+C b*X^10+C c*X^9+C e*X^3 := by
  refine ⟨(W.map π).coeff 11,(W.map π).coeff 10,(W.map π).coeff 9,(W.map π).coeff 3,?_⟩
  ext i
  simp only [coeff_add,coeff_C_mul_X_pow]
  by_cases h11 : i=11
  · subst i; norm_num
  by_cases h10 : i=10
  · subst i; norm_num
  by_cases h9 : i=9
  · subst i; norm_num
  by_cases h3 : i=3
  · subst i; norm_num
  simp only [if_neg h11,if_neg h10,if_neg h9,if_neg h3,add_zero]
  exact support π h hQ hD hd hw i (by omega)

lemma simple_support (π : R →+* F) (h : Approx (X^21*D) Q 11)
    (hQ : Q.map π = X^11) (hD : D.map π = X^1)
    (hd : d ≠ 0) (hw : Q^2-X^21*D = C d*W) :
    ∃ a b c : F, W.map π = C a*X^10+C b*X^8+C c*X^1 := by
  refine ⟨(W.map π).coeff 10,(W.map π).coeff 8,(W.map π).coeff 1,?_⟩
  ext i
  simp only [coeff_add,coeff_C_mul_X_pow]
  by_cases h10 : i=10
  · subst i; norm_num
  by_cases h8 : i=8
  · subst i; norm_num
  by_cases h1 : i=1
  · subst i; norm_num
  simp only [if_neg h10,if_neg h8,if_neg h1,add_zero]
  exact support π h hQ hD hd hw i (by omega)

end MF01.Sep7
