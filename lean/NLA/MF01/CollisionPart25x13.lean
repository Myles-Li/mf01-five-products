import NLA.MF01.CollisionPart21x13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def packed25_0 : ℕ := sliceCode 25 0 3
private theorem mass25_0 : (slice 25 0 3).mass=76301 := by decide +kernel
private theorem value25_0 : (slice 25 0 3).code=packed25_0 := by decide +kernel
private noncomputable def chunk25_0 : Block := ⟨76301,packed25_0⟩
private theorem valid25_0 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 94 chunk25_0 :=
  slice_valid x 25 0 3 mass25_0 value25_0

private noncomputable def packed25_3 : ℕ := sliceCode 25 3 11
private theorem mass25_3 : (slice 25 3 11).mass=38207 := by decide +kernel
private theorem value25_3 : (slice 25 3 11).code=packed25_3 := by decide +kernel
private noncomputable def chunk25_3 : Block := ⟨38207,packed25_3⟩
private theorem valid25_3 {F : Type*} [Field F] (x : Ix → F) :
    Valid x 120 73 chunk25_3 :=
  slice_valid x 25 3 11 mass25_3 value25_3

noncomputable def block25 : Block := Block.join 120 191691 chunk25_0 (chunk25_3)
theorem valid25 {F : Type*} [Field F] (x : Ix → F) : Valid x 120 94 block25 :=
  combine 3 (valid25_0 x) (valid25_3 x) (by decide)

end MF01.Seven.Big
