import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert10 : Table := ⟨
  data ⟨1,0,0,0,0⟩ (sparse% "work/n10_0.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n10_1.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n10_2.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n10_3.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n10_4.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n10_5.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n10_6.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n10_7.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n10_8.spr"),
  data ⟨10,3,2,2,1⟩ (sparse% "work/n10_9.spr"),
  data ⟨11,3,2,2,1⟩ (sparse% "work/n10_10.spr"),
  data ⟨12,4,3,2,2⟩ (sparse% "work/n10_11.spr"),
  data ⟨13,4,3,2,2⟩ (sparse% "work/n10_12.spr"),
  data ⟨14,4,3,2,2⟩ (sparse% "work/n10_13.spr"),
  data ⟨15,5,3,3,2⟩ (sparse% "work/n10_14.spr"),
  data ⟨16,5,4,3,2⟩ (sparse% "work/n10_15.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/n10_16.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n10_17.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n10_18.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n10_19.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n10_20.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n10_21.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n10_22.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n10_23.spr"),
  data ⟨20,6,5,4,3⟩ (sparse% "work/n10_24.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n10_25.spr"),
  data ⟨22,7,5,4,3⟩ (sparse% "work/n10_26.spr"),
  data ⟨23,7,5,4,3⟩ (sparse% "work/n10_27.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n10_28.spr"),
  data ⟨18,6,4,3,3⟩ (sparse% "work/n10_29.spr"),
  data ⟨17,5,4,3,2⟩ (sparse% "work/n10_30.spr"),
  data ⟨19,6,4,3,3⟩ (sparse% "work/n10_31.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n10_32.spr"),
  data ⟨25,8,6,5,3⟩ (sparse% "work/n10_33.spr"),
  data ⟨60,11,14,8,4⟩ (sparse% "work/n10_34.spr"),
  data ⟨51,8,11,6,2⟩ (sparse% "work/n10_35.spr"),
  data ⟨51,8,12,6,2⟩ (sparse% "work/n10_36.spr"),
  data ⟨50,6,11,5,2⟩ (sparse% "work/n10_37.spr"),
  data ⟨48,6,11,5,2⟩ (sparse% "work/n10_38.spr"),
  data ⟨43,6,10,4,2⟩ (sparse% "work/n10_39.spr")⟩
theorem checked10 : Audit 10 23 cert10 := by
  constructor <;> decide +kernel
#print axioms checked10
end MF01.Fibre
