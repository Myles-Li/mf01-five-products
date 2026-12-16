import NLA.MF01.ColMultipliers

namespace MF01.Terms19.ColPack.Cross
open Expr

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem checked : cert lhs goal correction = true := by decide +kernel

end MF01.Terms19.ColPack.Cross
