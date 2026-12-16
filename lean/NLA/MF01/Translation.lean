import NLA.MF01.Six
import Mathlib.Algebra.Polynomial.Taylor

/-! Translation acts on all six necessary equations. The constant term
of the translated quotient is absorbed into the remainder. -/

open Polynomial
namespace MF01.Six

variable {F : Type*} [Field F] {P S B L E f : F[X]} {n : ℕ}

lemma top_translate (a : F) (h : f.natDegree ≤ n) :
    (taylor a f).coeff n = f.coeff n := by
  rcases h.eq_or_lt with h|h
  · rw [← h,coeff_taylor_natDegree,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_taylor]
      exact h)]

lemma next_translate (a : F) (h : f.natDegree ≤ n+1) :
    (taylor a f).coeff n = f.coeff n + (n+1:F) * a * f.coeff (n+1) := by
  have hd : (hasseDeriv n f).natDegree ≤ 1 := (natDegree_hasseDeriv_le f n).trans (by omega)
  have hp : hasseDeriv n f = C ((hasseDeriv n f).coeff 0) +
      C ((hasseDeriv n f).coeff 1) * X := by
    ext i
    rw [coeff_add,coeff_C,coeff_C_mul_X]
    by_cases hi : i ≤ 1
    · have : i=0 ∨ i=1 := by omega
      rcases this with rfl|rfl <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),add_zero]
  rw [taylor_coeff,hp,eval_add,eval_mul,eval_C,eval_C,eval_X,hasseDeriv_coeff,hasseDeriv_coeff,
    zero_add,Nat.choose_self,Nat.cast_one,one_mul,show 1+n = n+1 by omega,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one]
  ring

lemma translate (h : Six P S B L E) (a : F) :
    Six (taylor a P) (taylor a S) (taylor a B)
      (taylor a L - C (L.eval a)) (taylor a E + taylor a B * C (L.eval a)) := by
  have hb : (taylor a B).coeff 7 = B.coeff 7 + 8*a := by
    rw [next_translate a h.degB,h.topB]
    norm_num
  have hs : (taylor a B).coeff 8 = 1 := (top_translate a h.degB).trans h.topB
  refine ⟨by rw [natDegree_taylor];exact h.degP,(top_translate a h.degP).trans h.topP,
    by rw [natDegree_taylor];exact h.degS,(top_translate a h.degS).trans h.topS,
    by rw [natDegree_taylor];exact h.degB,hs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← taylor_pow,← map_sub,natDegree_taylor]
    exact h.degG
  · rw [← taylor_pow,← map_sub,natDegree_taylor]
    exact h.degJ
  · rw [← taylor_pow,← map_sub,h.quotient,map_add,taylor_mul]
    ring
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_taylor]
      exact h.degL
    · rw [natDegree_C]
      decide
  · rw [coeff_sub,taylor_coeff_zero,coeff_C_zero,sub_self]
  · rw [coeff_sub,coeff_sub,coeff_C,coeff_C,if_neg (by decide),if_neg (by decide),
      next_translate a h.degL,top_translate a h.degL,hb]
    norm_num
    rw [mul_add,h.skewL]
    ring
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_taylor]
      exact h.degE
    · apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_taylor,add_zero]
      exact h.degB
  · rw [coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,hb,hs,next_translate a h.degE,
      top_translate a h.degE,h.skewE]
    norm_num
    ring

end MF01.Six
