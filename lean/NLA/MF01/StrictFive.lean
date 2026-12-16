import NLA.MF01.StrictSix
import NLA.MF01.Exclude821

/-! Exclude both orientations of the entire (8,21) group directly for
the real program model. The other five minimal pairs remain. -/
open Polynomial
namespace MF01

theorem impossible_8_21 (p : ℝ[X])
    (hp : Realizable 5 p) (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1) :
    ¬ (((X+1)^8 ∣ p+1 ∧ (X-1)^21 ∣ p-1) ∨
       ((X+1)^21 ∣ p+1 ∧ (X-1)^8 ∣ p-1)) := by
  rintro (⟨ha,hb⟩|⟨ha,hb⟩)
  · exact exclude_8_21 (candidate_of_gt165 hp hm hp' ha hb (by decide))
  · obtain ⟨hm',hp'',ha',hb'⟩ := mirror_contacts hm hp' ha hb
    exact exclude_8_21 (candidate_of_gt165 hp.mirror hm' hp'' ha' hb' (by decide))

theorem strict_five (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Candidate 9 19 ∨ Candidate 10 17 ∨ Candidate 11 16 ∨
      Candidate 12 14 ∨ Candidate 13 13 :=
  (strict_six p a b hp hm hp' ha hb hs).resolve_left exclude_8_21

end MF01
