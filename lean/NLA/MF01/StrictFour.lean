import NLA.MF01.StrictPowers
import NLA.MF01.JetExcludeCubic19

/-! Complete exclusion of (9,19) in both orientations. Outside the
integer box [10,18] × [10,18], the score is at most 162. -/
open Polynomial
namespace MF01

theorem impossible_9_19 (p : ℝ[X])
    (hp : Realizable 5 p) (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1) :
    ¬ (((X+1)^9 ∣ p+1 ∧ (X-1)^19 ∣ p-1) ∨
       ((X+1)^19 ∣ p+1 ∧ (X-1)^9 ∣ p-1)) := by
  rintro (⟨ha,hb⟩|⟨ha,hb⟩)
  · exact Hermite19.no_candidate (candidate_of_gt165 hp hm hp' ha hb (by decide))
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    exact Hermite19.no_candidate (candidate_of_gt165 hp.mirror hm' hp'' ha' hb' (by decide))

theorem strict_four (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Candidate 10 17 ∨ Candidate 11 16 ∨ Candidate 12 14 ∨ Candidate 13 13 :=
  (strict_five p a b hp hm hp' ha hb hs).resolve_left Hermite19.no_candidate

lemma sorted_box {p : ℝ[X]} {a b : ℕ}
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 162 < a * b) (hle : a≤b) : 10≤a ∧ b≤18 := by
  have hsum : a+b≤33 := by
    have ht := contact_sum hm hp' ha hb
    rcases hp.degree_five with h|⟨h,_⟩ <;> omega
  have h7 : 7≤a := by
    by_contra! h
    have hx : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases hx with h|h|h|h|h|h|h <;> subst a <;> omega
  have h8 : 8≤a := by
    by_contra! h
    have hn : a=7 := by omega
    subst a
    exact exclude31_7 (candidate_of_gt165 hp hm hp' ha
      ((pow_dvd_pow _ (by omega : 24≤b)).trans hb) (by decide))
  have h9 : 9≤a := by
    by_contra! h
    have hn : a=8 := by omega
    subst a
    exact impossible_8_21 p hp hm hp' (.inl ⟨ha,(pow_dvd_pow _ (by omega : 21≤b)).trans hb⟩)
  have h18 : b≤18 := by
    by_contra! h
    exact impossible_9_19 p hp hm hp' (.inl
      ⟨(pow_dvd_pow _ h9).trans ha,(pow_dvd_pow _ (by omega : 19≤b)).trans hb⟩)
  exact ⟨by by_contra! h; have := Nat.mul_le_mul (by omega : a≤9) h18; omega,h18⟩

theorem contact_box (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 162 < a * b) : 10≤a ∧ a≤18 ∧ 10≤b ∧ b≤18 := by
  rcases le_total a b with hl|hl
  · obtain ⟨h,k⟩ := sorted_box hp hm hp' ha hb hs hl
    omega
  obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
  obtain ⟨h,k⟩ := sorted_box hp.mirror hm' hp'' ha' hb' (by rwa [mul_comm]) hl
  omega

open LastGate

theorem strict_four_tests (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    reduced 10 17 ∨ reduced 11 16 ∨ reduced 12 14 ∨ reduced 13 13 := by
  apply (strict_powers p a b hp hm hp' ha hb hs).resolve_left
  rintro ⟨V,hV,g,_⟩
  let _ : CharP (IsLocalRing.ResidueField V) 19 := hV
  exact g.impossible

end MF01
