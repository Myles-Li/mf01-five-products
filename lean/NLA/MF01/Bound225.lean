import NLA.MF01.Certificate31_8
import NLA.MF01.Certificate31_9
import NLA.MF01.Certificate31_10
import NLA.MF01.Certificate31_11
import NLA.MF01.Certificate31_12
import NLA.MF01.Certificate31_13
import NLA.MF01.Certificate31_14
import NLA.MF01.Bound238

/-! The complete obstruction for all scores above 168 at contact sum 31. -/

open Polynomial

namespace MF01

open TriPoly

variable {p : ℝ[X]} {a b : ℕ}

theorem exclude31_8 : ¬ Candidate 8 23 :=
  TriPoly.exclude31 A8 B8 H8 G8 K8 U8 V8 Y8 Z8 d8 k8
    (by decide) (by decide) (by decide) checked8

theorem exclude31_9 : ¬ Candidate 9 22 :=
  TriPoly.exclude31 A9 B9 H9 G9 K9 U9 V9 Y9 Z9 d9 k9
    (by decide) (by decide) (by decide) checked9

theorem exclude31_10 : ¬ Candidate 10 21 :=
  TriPoly.exclude31 A10 B10 H10 G10 K10 U10 V10 Y10 Z10 d10 k10
    (by decide) (by decide) (by decide) checked10

theorem exclude31_11 : ¬ Candidate 11 20 :=
  TriPoly.exclude31 A11 B11 H11 G11 K11 U11 V11 Y11 Z11 d11 k11
    (by decide) (by decide) (by decide) checked11

theorem exclude31_12 : ¬ Candidate 12 19 :=
  TriPoly.exclude31 A12 B12 H12 G12 K12 U12 V12 Y12 Z12 d12 k12
    (by decide) (by decide) (by decide) checked12

theorem exclude31_13 : ¬ Candidate 13 18 :=
  TriPoly.exclude31 A13 B13 H13 G13 K13 U13 V13 Y13 Z13 d13 k13
    (by decide) (by decide) (by decide) checked13

theorem exclude31_14 : ¬ Candidate 14 17 :=
  TriPoly.exclude31 A14 B14 H14 G14 K14 U14 V14 Y14 Z14 d14 k14
    (by decide) (by decide) (by decide) checked14

lemma no_sum31_sorted (hle : a ≤ b) (hsum : a + b = 31) (hscore : 168 < a*b) :
    ¬ Candidate a b := by
  intro h
  have h8 : 8 ≤ a := by
    rcases threshold_cases hle (by omega) hscore with hh|hh|hh|hh|hh|hh|hh <;> omega
  have : a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  rcases this with h'|h'|h'|h'|h'|h'|h'|h' <;> subst a
  · exact exclude31_8 (h.down le_rfl (by omega))
  · exact exclude31_9 (h.down le_rfl (by omega))
  · exact exclude31_10 (h.down le_rfl (by omega))
  · exact exclude31_11 (h.down le_rfl (by omega))
  · exact exclude31_12 (h.down le_rfl (by omega))
  · exact exclude31_13 (h.down le_rfl (by omega))
  · exact exclude31_14 (h.down le_rfl (by omega))
  · exact exclude31_15 (h.down le_rfl (by omega))

theorem sum_le_30_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a*b) : a+b ≤ 30 := by
  have hsum := sum_le_31_of_score hp hm hp' ha hb hs
  by_contra! hh
  rcases le_total a b with h|h
  · exact no_sum31_sorted h (by omega) hs (candidate_of_score hp hm hp' ha hb hs)
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    have hs' : 168 < b*a := by rwa [mul_comm]
    exact no_sum31_sorted h (by omega) hs' (candidate_of_score hp.mirror hm' hp'' ha' hb' hs')

theorem bound225 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a * b ≤ 225 := by
  by_cases hs : 168 < a*b
  · have := sum_le_30_of_score hp hm hp' ha hb hs
    have hsq : (a+b)^2 ≤ 30^2 := Nat.pow_le_pow_left this _
    nlinarith [sq_nonneg ((a : ℤ)-b)]
  · omega

end MF01
