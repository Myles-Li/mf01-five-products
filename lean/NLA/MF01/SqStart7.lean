import NLA.MF01.WholeData7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma raw_top {K : Type*} [Field K] (x : Point K) : raw.top x := by
  refine ⟨by decide +kernel,?_,rfl,by decide +kernel,?_,rfl⟩
  all_goals
    change eval x [(⟨0,0,0,0,0⟩,1)] = 1
    simp [eval,val]

lemma raw_sqB : raw.sqB = true := by decide +kernel

lemma sq0 : Expr.fast 610 (combine raw.s raw.p 0) (layer raw.g 0) = true := by decide +kernel
lemma sq1 : Expr.fast 610 (combine raw.s raw.p 1) (layer raw.g 1) = true := by decide +kernel
lemma sq2 : Expr.fast 610 (combine raw.s raw.p 2) (layer raw.g 2) = true := by decide +kernel
lemma sq3 : Expr.fast 610 (combine raw.s raw.p 3) (layer raw.g 3) = true := by decide +kernel
lemma sq4 : Expr.fast 610 (combine raw.s raw.p 4) (layer raw.g 4) = true := by decide +kernel
lemma sq5 : Expr.fast 610 (combine raw.s raw.p 5) (layer raw.g 5) = true := by decide +kernel
lemma sq6 : Expr.fast 610 (combine raw.s raw.p 6) (layer raw.g 6) = true := by decide +kernel
lemma sq7 : Expr.fast 610 (combine raw.s raw.p 7) (layer raw.g 7) = true := by decide +kernel
lemma sq8 : Expr.fast 610 (combine raw.s raw.p 8) (layer raw.g 8) = true := by decide +kernel
lemma sq9 : Expr.fast 610 (combine raw.s raw.p 9) (layer raw.g 9) = true := by decide +kernel
lemma sq10 : Expr.fast 610 (combine raw.s raw.p 10) (layer raw.g 10) = true := by decide +kernel
lemma sq11 : Expr.fast 610 (combine raw.s raw.p 11) (layer raw.g 11) = true := by decide +kernel
lemma sq12 : Expr.fast 610 (combine raw.s raw.p 12) (layer raw.g 12) = true := by decide +kernel
lemma sq13 : Expr.fast 610 (combine raw.s raw.p 13) (layer raw.g 13) = true := by decide +kernel
lemma sq14 : Expr.fast 610 (combine raw.s raw.p 14) (layer raw.g 14) = true := by decide +kernel
lemma sq15 : Expr.fast 610 (combine raw.s raw.p 15) (layer raw.g 15) = true := by decide +kernel
lemma sq16 : Expr.fast 610 (combine raw.s raw.p 16) (layer raw.g 16) = true := by decide +kernel

end MF01.Whole7
