import NLA.MF01.JetTriSquareData19
import NLA.MF01.JetTriSplice19

namespace MF01.JetRadix.Tri.Square
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

lemma support : system.support false 19 := by
  unfold System.support valid3 valid System.norm System.normalized
  decide +kernel

lemma fixed : System.norm 19 4 0 system.m system.d ∧
    System.norm 19 4 1 system.m (2*system.d) := by
  unfold System.norm System.normalized
  decide +kernel

lemma constant : constant3 system.r19 ∧ constant3 system.r21 ∧ constant3 system.r25 := by
  unfold constant3
  decide +kernel

end MF01.JetRadix.Tri.Square
