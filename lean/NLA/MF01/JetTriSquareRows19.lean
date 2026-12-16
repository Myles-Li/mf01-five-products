import NLA.MF01.JetTriSquareData19
import NLA.MF01.JetCompactExpr19

namespace MF01.JetRadix.Tri.Square
open Expr

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def rad := 2^960

def testC (n : ℕ) := Compact.digits_ok rad 26 (cross system.s system.s n).c (system.rhs n).c
def testX (n : ℕ) := Compact.digits_ok rad 26 (cross system.s system.s n).x (system.rhs n).x
def testY (n : ℕ) := Compact.digits_ok rad 26 (cross system.s system.s n).y (system.rhs n).y

lemma top : ∀ i : Fin 20, testX i.val=true := by decide +kernel

end MF01.JetRadix.Tri.Square
