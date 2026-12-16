import NLA.MF01.CollisionPart25x13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed82_0 : ℕ := sliceCode 82 0 6
private theorem mass82_0 : (slice 82 0 6).mass=1504 := by decide +kernel
private theorem value82_0 : (slice 82 0 6).code=packed82_0 := by decide +kernel
private noncomputable def chunk82_0 : Block := ⟨1504,packed82_0⟩
private theorem valid82_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 37 chunk82_0 :=
  slice_valid x 82 0 6 mass82_0 value82_0

noncomputable def block82 : Block := chunk82_0
theorem valid82 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 37 block82 :=
  valid82_0 x

end MF01.Seven.Big
