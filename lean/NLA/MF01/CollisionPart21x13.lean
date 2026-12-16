import NLA.MF01.CollisionPart18x13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed21_0 : ℕ := sliceCode 21 0 3
private theorem mass21_0 : (slice 21 0 3).mass=94431 := by decide +kernel
private theorem value21_0 : (slice 21 0 3).code=packed21_0 := by decide +kernel
private noncomputable def chunk21_0 : Block := ⟨94431,packed21_0⟩
private theorem valid21_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 98 chunk21_0 :=
  slice_valid x 21 0 3 mass21_0 value21_0

private noncomputable def packed21_3 : ℕ := sliceCode 21 3 4
private theorem mass21_3 : (slice 21 3 4).mass=46221 := by decide +kernel
private theorem value21_3 : (slice 21 3 4).code=packed21_3 := by decide +kernel
private noncomputable def chunk21_3 : Block := ⟨46221,packed21_3⟩
private theorem valid21_3 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 77 chunk21_3 :=
  slice_valid x 21 3 4 mass21_3 value21_3

private noncomputable def packed21_7 : ℕ := sliceCode 21 7 8
private theorem mass21_7 : (slice 21 7 8).mass=8838 := by decide +kernel
private theorem value21_7 : (slice 21 7 8).code=packed21_7 := by decide +kernel
private noncomputable def chunk21_7 : Block := ⟨8838,packed21_7⟩
private theorem valid21_7 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 49 chunk21_7 :=
  slice_valid x 21 7 8 mass21_7 value21_7

noncomputable def block21 : Block := Block.join 120 191691 chunk21_0 (Block.join 120 255588 chunk21_3 (chunk21_7))
theorem valid21 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 98 block21 :=
  combine 3 (valid21_0 x) (combine 4 (valid21_3 x) (valid21_7 x) (by decide)) (by decide)

end MF01.Seven.Big
