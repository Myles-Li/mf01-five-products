import SliceSystem
import Sparse
namespace MF01.Fibre.Slice
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def record : Table := ⟨
  data ⟨0,0,0,0,0⟩ (sparse% "work/slice0.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/slice1.spr"),
  data ⟨1,1,0,0,0⟩ (sparse% "work/slice2.spr"),
  data ⟨2,1,1,0,0⟩ (sparse% "work/slice3.spr"),
  data ⟨2,1,1,1,0⟩ (sparse% "work/slice4.spr"),
  data ⟨3,2,1,1,1⟩ (sparse% "work/slice5.spr"),
  data ⟨2,2,1,1,1⟩ (sparse% "work/slice6.spr"),
  data ⟨4,2,2,1,1⟩ (sparse% "work/slice7.spr"),
  data ⟨4,3,2,1,1⟩ (sparse% "work/slice8.spr"),
  data ⟨5,2,2,2,1⟩ (sparse% "work/slice9.spr"),
  data ⟨5,3,2,2,1⟩ (sparse% "work/slice10.spr"),
  data ⟨6,4,3,2,2⟩ (sparse% "work/slice11.spr"),
  data ⟨6,4,2,2,2⟩ (sparse% "work/slice12.spr"),
  data ⟨7,4,3,2,2⟩ (sparse% "work/slice13.spr"),
  data ⟨7,5,3,3,2⟩ (sparse% "work/slice14.spr"),
  data ⟨7,5,4,2,2⟩ (sparse% "work/slice15.spr"),
  data ⟨0,0,0,0,0⟩ (sparse% "work/slice16.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/slice17.spr"),
  data ⟨1,1,0,0,0⟩ (sparse% "work/slice18.spr"),
  data ⟨2,1,1,0,0⟩ (sparse% "work/slice19.spr"),
  data ⟨2,1,1,1,0⟩ (sparse% "work/slice20.spr"),
  data ⟨3,2,1,1,1⟩ (sparse% "work/slice21.spr"),
  data ⟨3,2,1,1,1⟩ (sparse% "work/slice22.spr"),
  data ⟨4,2,2,1,1⟩ (sparse% "work/slice23.spr"),
  data ⟨8,6,5,4,3⟩ (sparse% "work/slice24.spr"),
  data ⟨9,7,5,4,3⟩ (sparse% "work/slice25.spr"),
  data ⟨9,7,5,4,3⟩ (sparse% "work/slice26.spr"),
  data ⟨10,7,5,4,3⟩ (sparse% "work/slice27.spr"),
  data ⟨4,3,2,1,1⟩ (sparse% "work/slice28.spr"),
  data ⟨7,6,4,3,3⟩ (sparse% "work/slice29.spr"),
  data ⟨7,5,4,3,2⟩ (sparse% "work/slice30.spr"),
  data ⟨8,5,4,3,3⟩ (sparse% "work/slice31.spr"),
  data ⟨9,7,5,4,3⟩ (sparse% "work/slice32.spr"),
  data ⟨11,8,6,5,3⟩ (sparse% "work/slice33.spr"),
  data ⟨28,11,13,8,4⟩ (sparse% "work/slice34.spr"),
  data ⟨25,8,10,6,2⟩ (sparse% "work/slice35.spr"),
  data ⟨26,8,11,6,2⟩ (sparse% "work/slice36.spr"),
  data ⟨25,6,10,5,2⟩ (sparse% "work/slice37.spr"),
  data ⟨24,6,10,5,2⟩ (sparse% "work/slice38.spr"),
  data ⟨22,6,9,4,2⟩ (sparse% "work/slice39.spr")⟩
theorem checked : Audit 0 0 record := by
  constructor <;> decide +kernel
#print axioms checked
end MF01.Fibre.Slice
