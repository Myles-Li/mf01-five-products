import NLA.MF01.Contact
import NLA.MF01.Rows

/-! Unconditional consequences of the *original* model and contact hypotheses.
    The reductions below are not a proof that the remaining systems are empty. -/

open Polynomial

namespace MF01

variable {p : ℝ[X]} {a b : ℕ}

theorem degree32_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a * b) : p.natDegree = 32 ∧ ∃ V, Program 5 V ∧ p ∈ V := by
  have := contact_sum hm hp' ha hb
  have := score_sum_lower hs
  exact hp.degree_five.resolve_left (by omega)

/-- A genuine bound on all programs whose outputs have degree below 32. -/
theorem score_le_156_of_not_full (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hd : p.natDegree ≠ 32) : a * b ≤ 156 := by
  have hl := hp.degree_five.resolve_right (by rintro ⟨he,_⟩; exact hd he)
  have := contact_sum hm hp' ha hb
  have hsq : (a + b) ^ 2 ≤ 25 ^ 2 := Nat.pow_le_pow_left (by omega) _
  nlinarith [sq_nonneg ((a : ℤ)-b)]

theorem rows_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a * b) :
    ∃ (S B L E : ℝ[X]) (w : ℝ), Rows (C p.leadingCoeff⁻¹ * p) S B L E w := by
  obtain ⟨hd,V,hV,hpV⟩ := degree32_of_score hp hm hp' ha hb hs
  obtain ⟨hmP,hdP⟩ := normalize_gate (by decide : 0 < 32) hd
  exact hV.rows (hV.scale_mem _ hpV) hmP hdP

/-- A necessary system. It has no program hypothesis: exclusions can be
    proved directly from exact polynomial identities over the reals. -/
def Candidate (a b : ℕ) : Prop :=
  ∃ (P S B L E : ℝ[X]) (w t : ℝ), Rows P S B L E w ∧ t ≠ 0 ∧
    (X+1)^a ∣ P + C t ∧ (X-1)^b ∣ P - C t

lemma candidate_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a * b) : Candidate a b := by
  obtain ⟨S,B,L,E,w,hrows⟩ := rows_of_score hp hm hp' ha hb hs
  have hd := (degree32_of_score hp hm hp' ha hb hs).1
  have hn : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  refine ⟨_,S,B,L,E,w,p.leadingCoeff⁻¹,hrows,inv_ne_zero (leadingCoeff_ne_zero.mpr hn),?_,?_⟩
  · simpa [mul_add] using ha.mul_left (C p.leadingCoeff⁻¹)
  · simpa [mul_sub] using hb.mul_left (C p.leadingCoeff⁻¹)

lemma Candidate.down {i j : ℕ} (h : Candidate a b) (hi : i ≤ a) (hj : j ≤ b) :
    Candidate i j := by
  obtain ⟨P,S,B,L,E,w,t,hr,ht,ha,hb⟩ := h
  exact ⟨P,S,B,L,E,w,t,hr,ht,(pow_dvd_pow _ hi).trans ha,(pow_dvd_pow _ hj).trans hb⟩

def Remaining : Prop :=
  Candidate 7 25 ∨ Candidate 8 22 ∨ Candidate 9 19 ∨ Candidate 10 17 ∨
  Candidate 11 16 ∨ Candidate 12 15 ∨ Candidate 13 13

lemma remaining_sorted (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a * b) (hle : a ≤ b) : Remaining := by
  have hd := (degree32_of_score hp hm hp' ha hb hs).1
  have hsum := contact_sum hm hp' ha hb
  have hc := candidate_of_score hp hm hp' ha hb hs
  rcases threshold_cases hle (by omega) hs with h|h|h|h|h|h|h
  · exact .inl (hc.down h.1 h.2)
  · exact .inr (.inl (hc.down h.1 h.2))
  · exact .inr (.inr (.inl (hc.down h.1 h.2)))
  · exact .inr (.inr (.inr (.inl (hc.down h.1 h.2))))
  · exact .inr (.inr (.inr (.inr (.inl (hc.down h.1 h.2)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (hc.down h.1 h.2))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (hc.down h.1 h.2))))))

/-- No sorting assumption. Every score above 168 forces one of the seven systems. -/
theorem remaining_of_score (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a * b) : Remaining := by
  rcases le_total a b with h|h
  · exact remaining_sorted hp hm hp' ha hb hs h
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    exact remaining_sorted hp.mirror hm' hp'' ha' hb' (by rwa [mul_comm]) h

end MF01
