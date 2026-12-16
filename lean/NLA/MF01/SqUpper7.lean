import NLA.MF01.SqMiddle7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma sq21 : Expr.fast 610 (combine raw.s raw.p 21) (layer raw.g 21) = true := by decide +kernel
lemma sq22 : Expr.fast 610 (combine raw.s raw.p 22) (layer raw.g 22) = true := by decide +kernel
lemma sq23 : Expr.fast 610 (combine raw.s raw.p 23) (layer raw.g 23) = true := by decide +kernel

end MF01.Whole7
