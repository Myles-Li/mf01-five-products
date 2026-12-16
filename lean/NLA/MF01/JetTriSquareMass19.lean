import NLA.MF01.JetTriSquareData19
import NLA.MF01.JetCompactExpr19

namespace MF01.JetRadix.Tri.Square
open Expr

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def valid3Expr {n : ℕ} (e f : Tri (Expr n)) :=
  Compact.valid (2^960) e.c f.c && Compact.valid (2^960) e.x f.x && Compact.valid (2^960) e.y f.y

lemma mass : ∀ i : Fin 20,
    valid3Expr (cross system.s system.s i.val) (system.rhs i.val)=true := by decide +kernel

end MF01.JetRadix.Tri.Square
