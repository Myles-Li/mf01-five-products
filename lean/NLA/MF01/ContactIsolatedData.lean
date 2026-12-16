import NLA.MF01.ContactSingleModel

/-! The remaining nonspecial square of degree seven. The cross
product gives determinant 2. -/
namespace MF01.LastGate.ContactLift.Single.Isolated
open Digits13 Digits13.Form

def m : Model where
  b := [[[2]],
    [[4]],
    [[6]],
    [[9]],
    [[6]],
    [[11]],
    [[12]],
    [[9]],
    [[1]]]
  k := [[[4]],
    [[3]],
    [[1]],
    [[6]],
    [[2]],
    [[5]],
    [[4]],
    []]
  n := [[],
    [],
    [],
    [],
    [],
    [],
    [[12]],
    [[5]],
    [[3]],
    [[10]],
    [[8]],
    [[1]],
    []]
  d := []
  l := ⟨[[],
    [[6]],
    [[5]],
    [[7]],
    [[7]]],
    [[],
    [[12]],
    [[8]],
    [[11]],
    [[1]]],
    [[],
    [[7]],
    [[12]],
    [[1]],
    []]⟩
  e := ⟨[[],
    [[1]],
    [[5]],
    [[8]],
    [[4]],
    [[5]],
    [[8]],
    [[8]],
    [[9]]],
    [[],
    [[2]],
    [[1]],
    [[4]],
    [[6]],
    [[7]],
    [[2]],
    [[12]],
    [[9]]],
    [[],
    [[12]],
    [],
    [[12]],
    [[4]],
    [],
    [[10]],
    [[4]],
    [[6]]]⟩
  sumL := [[],
    [[12]],
    [[6]],
    [[10]],
    [[8]]]
  sumE := [[],
    [[2]],
    [[5]],
    [[1]],
    [[8]],
    [[3]],
    [[4]],
    [[12]],
    [[10]]]
  q := [[],
    [],
    [[1]],
    [[1]],
    [[3]],
    [],
    [[1]],
    [[4]],
    [[12]]]

theorem correct : m.Correct (Data.tf*(X₃-1)^2*(X₃+1)) rightH
    (X₃^6*(X₃-1)^5) 1 0 2 6 where
  fourth := ⟨⟨64,1,1⟩,17,by decide +kernel⟩
  top := rfl
  lengths := by decide
  rem := ⟨⟨64,1,1⟩,13,by decide +kernel⟩
  div0 := ⟨⟨⟨64,1,1⟩,14,by decide +kernel⟩,rfl,by decide⟩
  div1 := ⟨⟨⟨64,1,1⟩,13,by decide +kernel⟩,rfl,by decide⟩
  div2 := ⟨⟨⟨64,1,1⟩,13,by decide +kernel⟩,rfl,by decide⟩
  comL := ⟨⟨64,1,1⟩,5,by decide +kernel⟩
  comE := ⟨⟨64,1,1⟩,9,by decide +kernel⟩
  square := ⟨⟨40,1,1⟩,9,by decide +kernel⟩
  seventh := ⟨⟨16,1,1⟩,1,by decide +kernel⟩
  minor := ⟨⟨72,1,1⟩,1,by decide +kernel⟩
  result := ⟨⟨112,1,1⟩,1,by decide +kernel⟩

end MF01.LastGate.ContactLift.Single.Isolated
