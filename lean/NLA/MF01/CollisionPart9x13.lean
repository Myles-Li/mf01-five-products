import NLA.MF01.CollisionSlice13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed9_0 : ℕ := sliceCode 9 0 2
private theorem mass9_0 : (slice 9 0 2).mass=122514 := by decide +kernel
private theorem value9_0 : (slice 9 0 2).code=packed9_0 := by decide +kernel
private noncomputable def chunk9_0 : Block := ⟨122514,packed9_0⟩
private theorem valid9_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 110 chunk9_0 :=
  slice_valid x 9 0 2 mass9_0 value9_0

private noncomputable def packed9_2 : ℕ := sliceCode 9 2 3
private theorem mass9_2 : (slice 9 2 3).mass=99882 := by decide +kernel
private theorem value9_2 : (slice 9 2 3).code=packed9_2 := by decide +kernel
private noncomputable def chunk9_2 : Block := ⟨99882,packed9_2⟩
private theorem valid9_2 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 96 chunk9_2 :=
  slice_valid x 9 2 3 mass9_2 value9_2

private noncomputable def packed9_5 : ℕ := sliceCode 9 5 11
private theorem mass9_5 : (slice 9 5 11).mass=52923 := by decide +kernel
private theorem value9_5 : (slice 9 5 11).code=packed9_5 := by decide +kernel
private noncomputable def chunk9_5 : Block := ⟨52923,packed9_5⟩
private theorem valid9_5 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 75 chunk9_5 :=
  slice_valid x 9 5 11 mass9_5 value9_5

noncomputable def block9 : Block := Block.join 120 127794 chunk9_0 (Block.join 120 191691 chunk9_2 (chunk9_5))
theorem valid9 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 110 block9 :=
  combine 2 (valid9_0 x) (combine 3 (valid9_2 x) (valid9_5 x) (by decide)) (by decide)

end MF01.Seven.Big
