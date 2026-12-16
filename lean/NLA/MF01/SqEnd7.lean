import NLA.MF01.SqUpper7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma sq24 : Expr.fast 610 (combine raw.s raw.p 24) (layer raw.g 24) = true := by decide +kernel
lemma sq25 : Expr.fast 610 (combine raw.s raw.p 25) (layer raw.g 25) = true := by decide +kernel

end MF01.Whole7
