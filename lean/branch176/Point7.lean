import Corner
import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F]
def cornerData : CornerTable := ⟨
  data ⟨0,0,0,0,0⟩ (sparse% "work/corner0.spr"),
  data ⟨0,0,0,0,0⟩ (sparse% "work/corner1.spr"),
  data ⟨0,1,0,0,0⟩ (sparse% "work/corner2.spr"),
  data ⟨0,1,1,0,0⟩ (sparse% "work/corner3.spr"),
  data ⟨0,1,1,1,0⟩ (sparse% "work/corner4.spr"),
  data ⟨0,2,1,1,1⟩ (sparse% "work/corner5.spr"),
  data ⟨0,2,1,1,1⟩ (sparse% "work/corner6.spr"),
  data ⟨0,2,2,1,1⟩ (sparse% "work/corner7.spr"),
  data ⟨0,3,2,1,1⟩ (sparse% "work/corner8.spr"),
  data ⟨0,3,2,2,1⟩ (sparse% "work/corner9.spr"),
  data ⟨0,3,2,2,1⟩ (sparse% "work/corner10.spr"),
  data ⟨0,4,3,2,2⟩ (sparse% "work/corner11.spr"),
  data ⟨0,4,3,2,2⟩ (sparse% "work/corner12.spr"),
  data ⟨0,4,3,2,2⟩ (sparse% "work/corner13.spr"),
  data ⟨0,5,3,3,2⟩ (sparse% "work/corner14.spr"),
  data ⟨0,5,4,3,2⟩ (sparse% "work/corner15.spr"),
  data ⟨0,0,0,0,0⟩ (sparse% "work/corner16.spr"),
  data ⟨0,0,0,0,0⟩ (sparse% "work/corner17.spr"),
  data ⟨0,1,0,0,0⟩ (sparse% "work/corner18.spr"),
  data ⟨0,1,1,0,0⟩ (sparse% "work/corner19.spr"),
  data ⟨0,1,1,1,0⟩ (sparse% "work/corner20.spr"),
  data ⟨0,2,1,1,1⟩ (sparse% "work/corner21.spr"),
  data ⟨0,2,1,1,1⟩ (sparse% "work/corner22.spr"),
  data ⟨0,2,2,1,0⟩ (sparse% "work/corner23.spr"),
  data ⟨0,5,5,4,3⟩ (sparse% "work/corner24.spr"),
  data ⟨0,7,5,4,3⟩ (sparse% "work/corner25.spr"),
  data ⟨0,7,5,4,3⟩ (sparse% "work/corner26.spr"),
  data ⟨0,7,5,4,3⟩ (sparse% "work/corner27.spr"),
  data ⟨0,3,2,1,1⟩ (sparse% "work/corner28.spr"),
  data ⟨0,6,4,3,3⟩ (sparse% "work/corner29.spr"),
  data ⟨0,5,4,3,2⟩ (sparse% "work/corner30.spr"),
  data ⟨0,6,4,3,3⟩ (sparse% "work/corner31.spr"),
  data ⟨0,7,5,4,3⟩ (sparse% "work/corner32.spr"),
  data ⟨0,8,6,5,3⟩ (sparse% "work/corner33.spr"),
  data ⟨0,6,9,7,6⟩ (sparse% "work/corner34.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner35.spr"),
  data ⟨0,2,7,5,4⟩ (sparse% "work/corner36.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner37.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner38.spr"),
  data ⟨0,1,5,4,3⟩ (sparse% "work/corner39.spr"),
  data ⟨0,6,9,7,6⟩ (sparse% "work/corner40.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner41.spr"),
  data ⟨0,2,7,5,4⟩ (sparse% "work/corner42.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner43.spr"),
  data ⟨0,2,6,5,3⟩ (sparse% "work/corner44.spr"),
  data ⟨0,1,4,4,3⟩ (sparse% "work/corner45.spr"),
  data ⟨0,6,9,7,6⟩ (sparse% "work/corner46.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner47.spr"),
  data ⟨0,2,7,5,4⟩ (sparse% "work/corner48.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner49.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner50.spr"),
  data ⟨0,1,5,4,3⟩ (sparse% "work/corner51.spr"),
  data ⟨0,6,9,7,6⟩ (sparse% "work/corner52.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner53.spr"),
  data ⟨0,2,7,5,4⟩ (sparse% "work/corner54.spr"),
  data ⟨0,2,5,5,4⟩ (sparse% "work/corner55.spr"),
  data ⟨0,2,6,5,4⟩ (sparse% "work/corner56.spr"),
  data ⟨0,1,5,4,3⟩ (sparse% "work/corner57.spr")⟩
theorem cornerChecked : CornerAudit 7 cornerData := by
  constructor <;> decide +kernel
#print axioms cornerChecked
end MF01.Fibre
