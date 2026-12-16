import NLA.MF01.JetTriSquareData19

namespace MF01.JetRadix.Tri.Square
open Expr
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

lemma odd_row : ∀ i : Fin 20, fast3 (2^960) 1
    (multiple 0 (2*system.d) (atN (take 1 system.l) i.val)) (system.skew i.val)=true := by
  decide +kernel

lemma final_row : ∀ i : Fin 20, fast3 (2^960) 1
    (atN (take 5 system.l) i.val) (atN system.r25 i.val)=true := by decide +kernel

end MF01.JetRadix.Tri.Square
