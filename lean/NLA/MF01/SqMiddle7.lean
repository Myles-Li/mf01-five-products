import NLA.MF01.SqStart7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma sq17 : Expr.fast 610 (combine raw.s raw.p 17) (layer raw.g 17) = true := by decide +kernel
lemma sq18 : Expr.fast 610 (combine raw.s raw.p 18) (layer raw.g 18) = true := by decide +kernel
lemma sq19 : Expr.fast 610 (combine raw.s raw.p 19) (layer raw.g 19) = true := by decide +kernel
lemma sq20 : Expr.fast 610 (combine raw.s raw.p 20) (layer raw.g 20) = true := by decide +kernel

end MF01.Whole7
