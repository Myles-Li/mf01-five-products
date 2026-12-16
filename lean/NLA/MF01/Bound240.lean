import NLA.MF01.Certificates32
import NLA.MF01.Exact32
import NLA.MF01.Bound256

/-! The full one-parameter stratum, coupled to all real straight-line programs. -/

open Polynomial

namespace MF01

open BiPoly

variable {p : ℝ[X]} {a b : ℕ}

theorem exclude32_7 : ¬ Candidate 7 25 :=
  BiPoly.exclude32 A7 H7 G7 U7 V7 d7 k7 (by decide) (by decide) (by decide) checked7

theorem exclude32_8 : ¬ Candidate 8 24 :=
  BiPoly.exclude32 A8 H8 G8 U8 V8 d8 k8 (by decide) (by decide) (by decide) checked8

theorem exclude32_9 : ¬ Candidate 9 23 :=
  BiPoly.exclude32 A9 H9 G9 U9 V9 d9 k9 (by decide) (by decide) (by decide) checked9

theorem exclude32_10 : ¬ Candidate 10 22 :=
  BiPoly.exclude32 A10 H10 G10 U10 V10 d10 k10 (by decide) (by decide) (by decide) checked10

theorem exclude32_11 : ¬ Candidate 11 21 :=
  BiPoly.exclude32 A11 H11 G11 U11 V11 d11 k11 (by decide) (by decide) (by decide) checked11

theorem exclude32_12 : ¬ Candidate 12 20 :=
  BiPoly.exclude32 A12 H12 G12 U12 V12 d12 k12 (by decide) (by decide) (by decide) checked12

theorem exclude32_13 : ¬ Candidate 13 19 :=
  BiPoly.exclude32 A13 H13 G13 U13 V13 d13 k13 (by decide) (by decide) (by decide) checked13

theorem exclude32_14 : ¬ Candidate 14 18 :=
  BiPoly.exclude32 A14 H14 G14 U14 V14 d14 k14 (by decide) (by decide) (by decide) checked14

theorem exclude32_15 : ¬ Candidate 15 17 :=
  BiPoly.exclude32 A15 H15 G15 U15 V15 d15 k15 (by decide) (by decide) (by decide) checked15

theorem exclude32_16 : ¬ Candidate 16 16 :=
  BiPoly.exclude32 A16 H16 G16 U16 V16 d16 k16 (by decide) (by decide) (by decide) checked16

lemma no_sum32_sorted (hle : a ≤ b) (hsum : a + b = 32) (hscore : 168 < a*b) :
    ¬ Candidate a b := by
  intro h
  have h7 : 7 ≤ a := by
    rcases threshold_cases hle (by omega) hscore with hh|hh|hh|hh|hh|hh|hh <;> omega
  have : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨
      a = 14 ∨ a = 15 ∨ a = 16 := by omega
  rcases this with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst a
  · exact exclude32_7 (h.down le_rfl (by omega))
  · exact exclude32_8 (h.down le_rfl (by omega))
  · exact exclude32_9 (h.down le_rfl (by omega))
  · exact exclude32_10 (h.down le_rfl (by omega))
  · exact exclude32_11 (h.down le_rfl (by omega))
  · exact exclude32_12 (h.down le_rfl (by omega))
  · exact exclude32_13 (h.down le_rfl (by omega))
  · exact exclude32_14 (h.down le_rfl (by omega))
  · exact exclude32_15 (h.down le_rfl (by omega))
  · exact exclude32_16 (h.down le_rfl (by omega))

theorem sum_le_31_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a*b) : a+b ≤ 31 := by
  have hsum := sum_le_32_of_score hp hm hp' ha hb hs
  by_contra! hh
  rcases le_total a b with h|h
  · exact no_sum32_sorted h (by omega) hs (candidate_of_score hp hm hp' ha hb hs)
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    have hs' : 168 < b*a := by rwa [mul_comm]
    exact no_sum32_sorted h (by omega) hs' (candidate_of_score hp.mirror hm' hp'' ha' hb' hs')

theorem bound240 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1) :
    a * b ≤ 240 := by
  by_cases hs : 168 < a*b
  · have := sum_le_31_of_score hp hm hp' ha hb hs
    have hsq : (a+b)^2 ≤ 31^2 := Nat.pow_le_pow_left this _
    nlinarith [sq_nonneg ((a : ℤ)-b)]
  · omega

theorem six_candidates_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a*b) :
    Candidate 8 22 ∨ Candidate 9 19 ∨ Candidate 10 17 ∨
    Candidate 11 16 ∨ Candidate 12 15 ∨ Candidate 13 13 :=
  (remaining_of_score hp hm hp' ha hb hs).resolve_left exclude32_7

end MF01
