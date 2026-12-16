import NLA.MF01.StrictReduction
import NLA.MF01.Certificate31_7
import NLA.MF01.Exact31

open Polynomial

namespace MF01

open TriPoly in
theorem exclude31_7 : ¬ Candidate 7 24 :=
  TriPoly.exclude31 A7 B7 H7 G7 K7 U7 V7 Y7 Z7 d7 k7
    (by decide) (by decide) (by decide) checked7

/-- The only remaining minimal pairs for the strict target. -/
theorem strict_six (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Candidate 8 21 ∨ Candidate 9 19 ∨ Candidate 10 17 ∨
    Candidate 11 16 ∨ Candidate 12 14 ∨ Candidate 13 13 :=
  (strict_cases_of_gt165 hp hm hp' ha hb hs).resolve_left exclude31_7

end MF01

