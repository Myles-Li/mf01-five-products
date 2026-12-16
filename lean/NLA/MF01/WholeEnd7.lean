import NLA.MF01.WholeVerify7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma raw_division : raw.division = true := by decide +kernel

theorem six_rows {K : Type*} [Field K] [CharZero K] (x : Point K)
    {P S B L E : Polynomial K}
    (h : Six P S B L E) (hp : Polynomial.reflect 32 P = rev x raw.p) :
    atV x raw.j 9 = 0 ∧ atV x raw.g 17 = 0 ∧ atV x raw.g 18 = 0 ∧
    atV x raw.g 19 = 0 ∧ atV x raw.e 21 = 0 ∧ atV x raw.e 25 = 0 :=
  raw.rows x h hp (raw_top x) raw_sqS raw_sqB raw_division

end MF01.Whole7
