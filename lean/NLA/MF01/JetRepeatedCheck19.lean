import NLA.MF01.JetRepeatedData19
import NLA.MF01.JetScatter19

namespace MF01.JetRadix.Bucket.Repeated

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem fastRows : ∀ i : Fin 21, system.quick (2^640) i.val=true := by decide +kernel

theorem tested : ∀ i : Fin 21, system.testAt (2^640) i.val=true := by
  intro i
  rw [← System.quick_eq]
  exact fastRows i

theorem accepted : system.support false 20 := by
  unfold System.support valid System.normal
  decide +kernel

end MF01.JetRadix.Bucket.Repeated
