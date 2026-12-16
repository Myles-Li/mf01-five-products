import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contact orders at two distinct endpoints, independent of any program model. -/

open Polynomial

namespace MF01

variable {p : ℝ[X]} {a b : ℕ}

lemma endpoint_coprime : IsCoprime (X + 1 : ℝ[X]) (X - 1) := by
  have h : IsUnit ((-1 : ℝ) - 1) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa using isCoprime_X_sub_C_of_isUnit_sub h

lemma endpoint_factor_degree (a b : ℕ) :
    ((X + 1 : ℝ[X]) ^ a * (X - 1) ^ b).natDegree = a + b := by
  have h : ((X + C (1 : ℝ)) ^ a * (X - C 1) ^ b).natDegree = a + b := by
    rw [((monic_X_add_C _).pow _).natDegree_mul ((monic_X_sub_C _).pow _),
        natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_sub_C, mul_one, mul_one]
  simpa using h

lemma endpoint_derivative_dvd (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    (X + 1) ^ (a - 1) * (X - 1) ^ (b - 1) ∣ derivative p := by
  apply endpoint_coprime.pow.mul_dvd
  · simpa using pow_sub_one_dvd_derivative_of_pow_dvd ha
  · simpa using pow_sub_one_dvd_derivative_of_pow_dvd hb

lemma endpoint_derivative_ne (hm : p.eval (-1) = -1) (hp : p.eval 1 = 1) :
    derivative p ≠ 0 := by
  intro h
  rw [eq_C_of_derivative_eq_zero h, eval_C] at hm hp
  linarith

lemma contact_sum (hm : p.eval (-1) = -1) (hp : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a + b ≤ p.natDegree + 1 := by
  have hn := endpoint_derivative_ne hm hp
  have hd := natDegree_le_of_dvd (endpoint_derivative_dvd ha hb) hn
  rw [endpoint_factor_degree] at hd
  have hd' := natDegree_derivative_lt (derivative_ne_zero.mp hn)
  omega

lemma score_sum_lower (h : 168 < a * b) : 26 ≤ a + b := by
  by_contra! hl
  have hs : (a + b) ^ 2 ≤ 25 ^ 2 := Nat.pow_le_pow_left (by omega) _
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- All minimal contact thresholds, after arranging the smaller order first. -/
lemma threshold_cases (hle : a ≤ b) (hs : a + b ≤ 33) (h : 168 < a * b) :
    (7 ≤ a ∧ 25 ≤ b) ∨ (8 ≤ a ∧ 22 ≤ b) ∨ (9 ≤ a ∧ 19 ≤ b) ∨
    (10 ≤ a ∧ 17 ≤ b) ∨ (11 ≤ a ∧ 16 ≤ b) ∨ (12 ≤ a ∧ 15 ≤ b) ∨
    (13 ≤ a ∧ 13 ≤ b) := by
  by_cases h13 : 13 ≤ a
  · omega
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
      a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases this with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> subst a <;> omega

/-- Exchange the two endpoints, including the sign change in the output. -/
lemma mirror_contacts (hm : p.eval (-1) = -1) (hp : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    let q := -(p.comp (-X))
    q.eval (-1) = -1 ∧ q.eval 1 = 1 ∧ (X + 1) ^ b ∣ q + 1 ∧ (X - 1) ^ a ∣ q - 1 := by
  dsimp only
  refine ⟨by simp [eval_comp, hp], by simp [eval_comp, hm], ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hb
    have he := congrArg (fun z : ℝ[X] => z.comp (-X)) ht
    rw [sub_comp, one_comp, mul_comp, pow_comp, sub_comp, X_comp, one_comp,
      show (-X - 1 : ℝ[X]) = (-1) * (X + 1) by ring, mul_pow] at he
    refine ⟨-((-1) ^ b * t.comp (-X)), ?_⟩
    rw [show -p.comp (-X) + 1 = -(p.comp (-X) - 1) by ring, he]
    ring
  · obtain ⟨t, ht⟩ := ha
    have he := congrArg (fun z : ℝ[X] => z.comp (-X)) ht
    rw [add_comp, one_comp, mul_comp, pow_comp, add_comp, X_comp, one_comp,
      show (-X + 1 : ℝ[X]) = (-1) * (X - 1) by ring, mul_pow] at he
    refine ⟨-((-1) ^ a * t.comp (-X)), ?_⟩
    rw [show -p.comp (-X) - 1 = -(p.comp (-X) + 1) by ring, he]
    ring

end MF01
