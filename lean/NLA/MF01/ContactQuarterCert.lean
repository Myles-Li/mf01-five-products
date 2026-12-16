import NLA.MF01.ContactSingleModel

/-! The model makes K zero, so the two ordinary tests vanish. The
last identity instead uses the first nonzero lower gap. -/
namespace MF01.LastGate.ContactLift.Quarter.Test
open Digits13 Digits13.Form Single CrossLift

def m : Model where
  b := [[],
    [],
    [],
    [[0,1]],
    [[1,9]],
    [[9,6]],
    [[6,9]],
    [[9,1]],
    [[1]]]
  k := [[],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  n := [[],
    [],
    [],
    [],
    [],
    [],
    [[3,5,4,5,3]],
    [[6,3,3,8,2]],
    [[10,12,7,5]],
    [[8,0,12,4,10]],
    [[6,5,1,11,9]],
    [[6,1,12,6,2]],
    []]
  d := [[[10,8,9,8,10]],
    [[2,6,12,1,6]],
    [[8,8,8,11,3]],
    [[2,1,10,12,1]],
    [[10,11,5,4]],
    [[6,12,6]],
    [[3,4]],
    [[1]]]
  l := ⟨[[],
    [[9,5,7,6]],
    [[8,6,7]],
    [[7,6]],
    [[7]]],
    [[],
    [[0,12,11,12]],
    [[1,2,1]],
    [[11,12]],
    [[1]]],
    [[],
    [[1,0,3,8,4,2,2]],
    [[4,3,9,10,11,11]],
    [[6,1,12,6,2]],
    []]⟩
  e := ⟨[[],
    [],
    [],
    [],
    [[0,4,8,6,7]],
    [[4,10,7,2,11]],
    [[3,11,9,10,3]],
    [[3,10,7,2,11]],
    [[4,4,8,6,7]]],
    [[],
    [],
    [],
    [],
    [[0,0,1,2,1]],
    [[0,0,9,5,9]],
    [[0,0,6,12,6]],
    [[0,0,9,5,9]],
    [[0,0,1,2,1]]],
    [[],
    [],
    [],
    [],
    [[0,12,0,10,5,9,11,11]],
    [[12,0,7,8,5,3,8,8]],
    [[3,6,5,7,7,2,1,1]],
    [[10,5,8,0,3,3,8,8]],
    [[1,3,6,1,6,9,11,11]]]⟩
  sumL := [[],
    [[0,0,12,6,3,2,11,5]],
    [[4,6,1,8,2,4,1,6,3]],
    [[5,1,8,5,7,4,7,8,4]],
    [[4,7,1,1,0,11,9,8]]]
  sumE := [[],
    [],
    [],
    [],
    [[0,0,0,1,7,10,11,2,8]],
    [[0,9,8,2,0,8,6,12,1,10]],
    [[0,6,10,7,9,9,11,6,3,5]],
    [[0,2,1,0,2,4,10,4,6,9]],
    [[0,6,11,6,1,9,3,3,9]]]
  q := [[],
    [],
    [[0,0,0,0,1,1,4,6,11,4,0,9,11,6,12]],
    [[0,0,5,10,3,9,2,6,3,10,4,2,0,11,9,4]],
    [[3,9,8,4,9,2,7,11,6,0,4,11,12,12,2,11,9]],
    [[1,3,0,5,1,2,5,11,9,4,2,2,4,6,5,5,11]],
    [[5,10,12,8,0,1,9,2,2,2,8,2,6,9,10,8,3]],
    [[1,0,10,8,1,6,1,3,7,3,6,8,2,6,5,12]],
    [[3,4,5,9,2,12,6,4,9,8,7,3,10,1,12]]]

def dual5 := m.col m.sumE 5*m.last m.q-m.last m.sumE*m.col m.q 5
def dual6 := m.last m.sumE*m.col m.q 6-m.col m.sumE 6*m.last m.q
def normal := m.last m.sumE-(3*X₁-8)*m.col m.sumE 6-(2*X₁-6)*m.col m.sumE 5
def p : Form := table [[0,10,4,6,3,12,3,5,2,7,9]]
def q : Form := table [[11,6,5,12,8,7,4,12,4,12,9]]
def target := 8*X₁^3*(X₁+9)^2*(X₁+8)^4*(X₁+1)^10*(X₁+3)*(X₁-1)^2*(X₁^2+10*X₁+1)

theorem end_check : Check (normal*(p*dual5+q*dual6)) target :=
  ⟨⟨112,68,1⟩,68,by decide +kernel⟩

def octic := X₃^3*(X₃-1)^4*(X₃+X₁)
theorem oct_check : Check (stk m.b) octic := ⟨⟨36,3,1⟩,27,by decide +kernel⟩

theorem correct : m.Correct (octic^2) (X₃^6*(X₃-1)^6)
    ((X₃-1)^3*(X₃^6*(X₃+X₁)^2)^2) 1 0 0 0 where
  fourth := ⟨⟨48,4,1⟩,68,by decide +kernel⟩
  top := rfl
  lengths := by decide
  rem := ⟨⟨64,5,1⟩,100,by decide +kernel⟩
  div0 := ⟨⟨⟨64,10,1⟩,140,by decide +kernel⟩,rfl,by decide⟩
  div1 := ⟨⟨⟨64,10,1⟩,140,by decide +kernel⟩,rfl,by decide⟩
  div2 := ⟨⟨⟨64,10,1⟩,140,by decide +kernel⟩,rfl,by decide⟩
  comL := ⟨⟨72,24,1⟩,120,by decide +kernel⟩
  comE := ⟨⟨72,25,1⟩,225,by decide +kernel⟩
  square := ⟨⟨48,18,1⟩,162,by decide +kernel⟩
  seventh := ⟨⟨32,2,1⟩,2,by decide +kernel⟩
  minor := ⟨⟨88,50,1⟩,50,by decide +kernel⟩
  result := ⟨⟨120,64,1⟩,64,by decide +kernel⟩

end MF01.LastGate.ContactLift.Quarter.Test
