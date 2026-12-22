import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert0 : Table := ⟨
  data ⟨1,0,0,0,0⟩ (sparse% "work/n0_0.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n0_1.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n0_2.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n0_3.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n0_4.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n0_5.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n0_6.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n0_7.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n0_8.spr"),
  data ⟨10,3,2,2,1⟩ (sparse% "work/n0_9.spr"),
  data ⟨11,3,2,2,1⟩ (sparse% "work/n0_10.spr"),
  data ⟨12,4,3,2,2⟩ (sparse% "work/n0_11.spr"),
  data ⟨13,4,3,2,2⟩ (sparse% "work/n0_12.spr"),
  data ⟨14,4,3,2,2⟩ (sparse% "work/n0_13.spr"),
  data ⟨15,5,3,3,2⟩ (sparse% "work/n0_14.spr"),
  data ⟨16,5,4,3,2⟩ (sparse% "work/n0_15.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/n0_16.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n0_17.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n0_18.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n0_19.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n0_20.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n0_21.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n0_22.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n0_23.spr"),
  data ⟨20,6,5,4,3⟩ (sparse% "work/n0_24.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n0_25.spr"),
  data ⟨22,7,5,4,3⟩ (sparse% "work/n0_26.spr"),
  data ⟨23,7,5,4,3⟩ (sparse% "work/n0_27.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n0_28.spr"),
  data ⟨18,6,4,3,3⟩ (sparse% "work/n0_29.spr"),
  data ⟨17,5,4,3,2⟩ (sparse% "work/n0_30.spr"),
  data ⟨19,6,4,3,3⟩ (sparse% "work/n0_31.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n0_32.spr"),
  data ⟨25,8,6,5,3⟩ (sparse% "work/n0_33.spr"),
  data ⟨63,11,15,8,4⟩ (sparse% "work/n0_34.spr"),
  data ⟨55,8,12,6,2⟩ (sparse% "work/n0_35.spr"),
  data ⟨55,8,13,6,2⟩ (sparse% "work/n0_36.spr"),
  data ⟨54,6,12,5,2⟩ (sparse% "work/n0_37.spr"),
  data ⟨52,6,12,5,2⟩ (sparse% "work/n0_38.spr"),
  data ⟨48,6,11,4,2⟩ (sparse% "work/n0_39.spr")⟩
theorem checked0 : Audit 0 19 cert0 := by
  constructor <;> decide +kernel
#print axioms checked0
end MF01.Fibre
