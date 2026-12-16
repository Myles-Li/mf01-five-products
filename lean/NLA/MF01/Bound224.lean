import NLA.MF01.FiveCandidates
import NLA.MF01.Elim30_15

open Polynomial

namespace MF01

open ScalarRows.Cert15 in
theorem exclude30_15 : ¬ Candidate 15 15 :=
  z.exclude30_square (by decide) (by decide) (by decide) setup top middle quot tail elim

theorem bound224 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a * b ≤ 224 := by
  by_contra! h
  have hs : 168 < a*b := by omega
  have hsum := sum_le_30_of_score hp hm hp' ha hb hs
  have he : a=b := by
    have hsq : (a+b)^2 ≤ 30^2 := Nat.pow_le_pow_left hsum _
    by_contra hne
    have hn : (a:ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    nlinarith [sq_pos_of_ne_zero hn]
  have h15 : 15 ≤ a := by
    by_contra! hlt
    have := Nat.mul_le_mul (by omega : a ≤ 14) (by omega : b ≤ 14)
    omega
  exact exclude30_15 ((candidate_of_score hp hm hp' ha hb hs).down h15 (by omega))

end MF01
