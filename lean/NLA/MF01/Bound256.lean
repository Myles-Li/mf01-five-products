import NLA.MF01.Certificates33

/-! Elimination of the largest contact sum, without any restriction to a
    nondegenerate part of the program space. -/

open Polynomial

namespace MF01

variable {p : ℝ[X]} {a b : ℕ}

lemma no_sum33_sorted (hle : a ≤ b) (hsum : a + b = 33) (hscore : 168 < a*b) :
    ¬ Candidate a b := by
  intro h
  have h7 : 7 ≤ a := by
    rcases threshold_cases hle hsum.le hscore with hh|hh|hh|hh|hh|hh|hh <;> omega
  have : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨
      a = 14 ∨ a = 15 ∨ a = 16 := by omega
  rcases this with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst a
  · exact exclude33_7 (h.down le_rfl (by omega))
  · exact exclude33_8 (h.down le_rfl (by omega))
  · exact exclude33_9 (h.down le_rfl (by omega))
  · exact exclude33_10 (h.down le_rfl (by omega))
  · exact exclude33_11 (h.down le_rfl (by omega))
  · exact exclude33_12 (h.down le_rfl (by omega))
  · exact exclude33_13 (h.down le_rfl (by omega))
  · exact exclude33_14 (h.down le_rfl (by omega))
  · exact exclude33_15 (h.down le_rfl (by omega))
  · exact exclude33_16 (h.down le_rfl (by omega))

theorem sum_le_32_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a*b) : a+b ≤ 32 := by
  have hd := (degree32_of_score hp hm hp' ha hb hs).1
  have hsum := contact_sum hm hp' ha hb
  by_contra! hh
  rcases le_total a b with h|h
  · exact no_sum33_sorted h (by omega) hs (candidate_of_score hp hm hp' ha hb hs)
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    have hs' : 168 < b*a := by rwa [mul_comm]
    exact no_sum33_sorted h (by omega) hs' (candidate_of_score hp.mirror hm' hp'' ha' hb' hs')

theorem bound256 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a * b ≤ 256 := by
  by_cases hs : 168 < a*b
  · have := sum_le_32_of_score hp hm hp' ha hb hs
    have hsq : (a+b)^2 ≤ 32^2 := Nat.pow_le_pow_left this _
    nlinarith [sq_nonneg ((a : ℤ)-b)]
  · omega

end MF01
