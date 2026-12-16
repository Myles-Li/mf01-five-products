import NLA.MF01.CollisionPart17x13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed18_0 : ℕ := sliceCode 18 0 3
private theorem mass18_0 : (slice 18 0 3).mass=108432 := by decide +kernel
private theorem value18_0 : (slice 18 0 3).code=packed18_0 := by decide +kernel
private noncomputable def chunk18_0 : Block := ⟨108432,packed18_0⟩
private theorem valid18_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 101 chunk18_0 :=
  slice_valid x 18 0 3 mass18_0 value18_0

private noncomputable def packed18_3 : ℕ := sliceCode 18 3 4
private theorem mass18_3 : (slice 18 3 4).mass=56408 := by decide +kernel
private theorem value18_3 : (slice 18 3 4).code=packed18_3 := by decide +kernel
private noncomputable def chunk18_3 : Block := ⟨56408,packed18_3⟩
private theorem valid18_3 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 80 chunk18_3 :=
  slice_valid x 18 3 4 mass18_3 value18_3

private noncomputable def packed18_7 : ℕ := sliceCode 18 7 8
private theorem mass18_7 : (slice 18 7 8).mass=11295 := by decide +kernel
private theorem value18_7 : (slice 18 7 8).code=packed18_7 := by decide +kernel
private noncomputable def chunk18_7 : Block := ⟨11295,packed18_7⟩
private theorem valid18_7 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 52 chunk18_7 :=
  slice_valid x 18 7 8 mass18_7 value18_7

noncomputable def block18 : Block := Block.join 120 191691 chunk18_0 (Block.join 120 255588 chunk18_3 (chunk18_7))
theorem valid18 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 101 block18 :=
  combine 3 (valid18_0 x) (combine 4 (valid18_3 x) (valid18_7 x) (by decide)) (by decide)

end MF01.Seven.Big
