import NLA.MF01.SqEnd7
import Mathlib.Tactic.IntervalCases

namespace MF01.Whole7
open Terms19 (Point)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

lemma raw_sqS : raw.sqS = true := by
  simp only [Data.sqS,squareTest,List.all_eq_true,List.mem_range]
  intro i hi
  interval_cases i
  · exact sq0
  · exact sq1
  · exact sq2
  · exact sq3
  · exact sq4
  · exact sq5
  · exact sq6
  · exact sq7
  · exact sq8
  · exact sq9
  · exact sq10
  · exact sq11
  · exact sq12
  · exact sq13
  · exact sq14
  · exact sq15
  · exact sq16
  · exact sq17
  · exact sq18
  · exact sq19
  · exact sq20
  · exact sq21
  · exact sq22
  · exact sq23
  · exact sq24
  · exact sq25

end MF01.Whole7
