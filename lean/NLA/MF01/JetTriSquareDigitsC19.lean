import NLA.MF01.JetTriSquareData19
import NLA.MF01.JetCompactExpr19

namespace MF01.JetRadix.Tri.Square

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

lemma digitsC : ∀ i : Fin 20, Compact.digits_ok (2^960) 26
    (cross system.s system.s i.val).c (system.rhs i.val).c=true := by decide +kernel

end MF01.JetRadix.Tri.Square
