import NLA.MF01.Bound225
import NLA.MF01.Sound30
import NLA.MF01.Elim30_8

open Polynomial

namespace MF01

open ScalarRows.Cert8 in
theorem exclude30_8 : ¬ Candidate 8 22 :=
  z.exclude30 (by decide) (by decide) (by decide) setup top middle quot tail elim

/-- An unconditional reduction from every program and either endpoint ordering. -/
theorem five_candidates_of_score (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 168 < a*b) :
    Candidate 9 19 ∨ Candidate 10 17 ∨ Candidate 11 16 ∨
    Candidate 12 15 ∨ Candidate 13 13 :=
  (six_candidates_of_score hp hm hp' ha hb hs).resolve_left exclude30_8

end MF01
