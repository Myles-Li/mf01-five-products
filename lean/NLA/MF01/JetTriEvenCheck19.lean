import NLA.MF01.JetTriEvenData19

namespace MF01.JetRadix.Tri.Even

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

lemma az_main : ∀ i : Fin 6, az.mainRow (2^320) i.val=true := by decide +kernel
lemma az_rest : ∀ i : Fin 6, az.rest (2^320) i.val=true := by decide +kernel
lemma qb_main : ∀ i : Fin 2, qb.mainRow (2^160) i.val=true := by decide +kernel
lemma qb_rest : ∀ i : Fin 2, qb.rest (2^160) i.val=true := by decide +kernel

lemma az_support : az.support true 5 := by
  unfold System.support valid3 valid System.norm System.normalized
  decide +kernel

lemma qb_support : qb.support false 1 := by
  unfold System.support valid3 valid System.norm System.normalized
  decide +kernel

lemma az_fixed : System.norm 5 4 0 az.m az.d ∧ System.norm 5 4 2 az.m az.d := by
  unfold System.norm System.normalized
  decide +kernel

lemma qb_fixed : System.norm 1 4 0 qb.m qb.d ∧ System.norm 1 4 2 qb.m qb.d := by
  unfold System.norm System.normalized
  decide +kernel

end MF01.JetRadix.Tri.Even
