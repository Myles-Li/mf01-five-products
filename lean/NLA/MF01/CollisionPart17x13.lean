import NLA.MF01.CollisionPart9x13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed17_0 : ℕ := sliceCode 17 0 3
private theorem mass17_0 : (slice 17 0 3).mass=120007 := by decide +kernel
private theorem value17_0 : (slice 17 0 3).code=packed17_0 := by decide +kernel
private noncomputable def chunk17_0 : Block := ⟨120007,packed17_0⟩
private theorem valid17_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 102 chunk17_0 :=
  slice_valid x 17 0 3 mass17_0 value17_0

private noncomputable def packed17_3 : ℕ := sliceCode 17 3 4
private theorem mass17_3 : (slice 17 3 4).mass=60311 := by decide +kernel
private theorem value17_3 : (slice 17 3 4).code=packed17_3 := by decide +kernel
private noncomputable def chunk17_3 : Block := ⟨60311,packed17_3⟩
private theorem valid17_3 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 81 chunk17_3 :=
  slice_valid x 17 3 4 mass17_3 value17_3

private noncomputable def packed17_7 : ℕ := sliceCode 17 7 8
private theorem mass17_7 : (slice 17 7 8).mass=12186 := by decide +kernel
private theorem value17_7 : (slice 17 7 8).code=packed17_7 := by decide +kernel
private noncomputable def chunk17_7 : Block := ⟨12186,packed17_7⟩
private theorem valid17_7 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 53 chunk17_7 :=
  slice_valid x 17 7 8 mass17_7 value17_7

noncomputable def block17 : Block := Block.join 120 191691 chunk17_0 (Block.join 120 255588 chunk17_3 (chunk17_7))
theorem valid17 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 102 block17 :=
  combine 3 (valid17_0 x) (combine 4 (valid17_3 x) (valid17_7 x) (by decide)) (by decide)

end MF01.Seven.Big
