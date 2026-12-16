import NLA.MF01.JetEvenSquareData19
import NLA.MF01.JetScatter19

namespace MF01.JetRadix.Bucket.EvenSquare
open Expr Axial

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev data := system.data
def rad := 2^832
def mainRow (i : ℕ) := fast rad 26 (part data.s data.s i) (system.rhs i)

theorem square : ∀ i : Fin 28, mainRow i.val=true := by decide +kernel

end MF01.JetRadix.Bucket.EvenSquare
