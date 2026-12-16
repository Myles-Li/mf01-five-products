import NLA.MF01.Bridge

/-!
# The inclusive threshold for the five-product problem

This file includes equality at 168. We work directly above 165 because
neither 166 nor 167 can occur with the contact sum at most 33.
-/

open Polynomial

namespace MF01

variable {p : ℝ[X]} {a b : ℕ}

/-- Any score above 165 forces the full chain of degree doublings. -/
theorem full_of_gt165 (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) : p.natDegree = 32 ∧ ∃ V, Program 5 V ∧ p ∈ V := by
  apply hp.degree_five.resolve_left
  intro small
  have := score_le_156_of_not_full hp hm hp' ha hb (by omega)
  omega

theorem candidate_of_gt165 (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) : Candidate a b := by
  obtain ⟨hd,V,hV,hpV⟩ := full_of_gt165 hp hm hp' ha hb hs
  obtain ⟨hmP,hdP⟩ := normalize_gate (by decide : 0 < 32) hd
  obtain ⟨S,B,L,E,w,hrows⟩ := hV.rows (hV.scale_mem _ hpV) hmP hdP
  have hn : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  refine ⟨_,S,B,L,E,w,p.leadingCoeff⁻¹,hrows,inv_ne_zero (leadingCoeff_ne_zero.mpr hn),?_,?_⟩
  · simpa [mul_add] using ha.mul_left (C p.leadingCoeff⁻¹)
  · simpa [mul_sub] using hb.mul_left (C p.leadingCoeff⁻¹)

lemma thresholds_gt165 (hle : a ≤ b) (hs : a + b ≤ 33) (h : 165 < a * b) :
    (7 ≤ a ∧ 24 ≤ b) ∨ (8 ≤ a ∧ 21 ≤ b) ∨ (9 ≤ a ∧ 19 ≤ b) ∨
    (10 ≤ a ∧ 17 ≤ b) ∨ (11 ≤ a ∧ 16 ≤ b) ∨ (12 ≤ a ∧ 14 ≤ b) ∨
    (13 ≤ a ∧ 13 ≤ b) := by
  by_cases h13 : 13 ≤ a
  · omega
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
      a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases this with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12 <;> subst a <;> omega

def StrictCases : Prop :=
  Candidate 7 24 ∨ Candidate 8 21 ∨ Candidate 9 19 ∨ Candidate 10 17 ∨
  Candidate 11 16 ∨ Candidate 12 14 ∨ Candidate 13 13

lemma strict_sorted (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) (hle : a ≤ b) : StrictCases := by
  have hd := (full_of_gt165 hp hm hp' ha hb hs).1
  have hsum := contact_sum hm hp' ha hb
  have hc := candidate_of_gt165 hp hm hp' ha hb hs
  rcases thresholds_gt165 hle (by omega) hs with h|h|h|h|h|h|h
  · exact .inl (hc.down h.1 h.2)
  · exact .inr (.inl (hc.down h.1 h.2))
  · exact .inr (.inr (.inl (hc.down h.1 h.2)))
  · exact .inr (.inr (.inr (.inl (hc.down h.1 h.2))))
  · exact .inr (.inr (.inr (.inr (.inl (hc.down h.1 h.2)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (hc.down h.1 h.2))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (hc.down h.1 h.2))))))

/-- Both orders of the endpoints and all budgets up to five are included. -/
theorem strict_cases_of_gt165 (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) : StrictCases := by
  rcases le_total a b with h|h
  · exact strict_sorted hp hm hp' ha hb hs h
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    exact strict_sorted hp.mirror hm' hp'' ha' hb' (by rwa [mul_comm]) h

end MF01

