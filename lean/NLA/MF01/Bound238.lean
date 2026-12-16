import NLA.MF01.Exact31
import NLA.MF01.Certificate31_15
import NLA.MF01.Bound240

/-! The highest remaining pair at contact sum 31. -/

open Polynomial

namespace MF01

open TriPoly

theorem exclude31_15 : ¬ Candidate 15 16 :=
  TriPoly.exclude31 A15 B15 H15 G15 K15 U15 V15 Y15 Z15 d15 k15
    (by decide) (by decide) (by decide) checked15

lemma threshold238 {a b : ℕ} (h : 238 < a*b) (hs : a+b ≤ 31) (hle : a ≤ b) :
    15 ≤ a ∧ 16 ≤ b := by
  by_cases ha : a ≤ 14
  · have h1 := Nat.mul_le_mul_left a hs
    have h2 : a * 31 ≤ 238 + a*a := by
      nlinarith [Nat.mul_le_mul_left a ha]
    nlinarith
  by_cases hb : b ≤ 15
  · have := Nat.mul_le_mul (hle.trans hb) hb
    omega
  omega

theorem bound238 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a * b ≤ 238 := by
  by_contra! h
  have hs : 168 < a*b := by omega
  have hsum := sum_le_31_of_score hp hm hp' ha hb hs
  apply exclude31_15
  rcases le_total a b with hle|hle
  · obtain ⟨hl,hr⟩ := threshold238 h hsum hle
    exact (candidate_of_score hp hm hp' ha hb hs).down hl hr
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    rw [mul_comm] at h hs
    obtain ⟨hl,hr⟩ := threshold238 h (by omega) hle
    exact (candidate_of_score hp.mirror hm' hp'' ha' hb' hs).down hl hr

end MF01
