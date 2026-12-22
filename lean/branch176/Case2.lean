import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert2 : Table := ⟨
  data ⟨1,0,0,0,0⟩ (sparse% "work/n2_0.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n2_1.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n2_2.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n2_3.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n2_4.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n2_5.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n2_6.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n2_7.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n2_8.spr"),
  data ⟨10,3,2,2,1⟩ (sparse% "work/n2_9.spr"),
  data ⟨11,3,2,2,1⟩ (sparse% "work/n2_10.spr"),
  data ⟨12,4,3,2,2⟩ (sparse% "work/n2_11.spr"),
  data ⟨13,4,3,2,2⟩ (sparse% "work/n2_12.spr"),
  data ⟨14,4,3,2,2⟩ (sparse% "work/n2_13.spr"),
  data ⟨15,5,3,3,2⟩ (sparse% "work/n2_14.spr"),
  data ⟨16,5,4,3,2⟩ (sparse% "work/n2_15.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/n2_16.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n2_17.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n2_18.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n2_19.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n2_20.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n2_21.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n2_22.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n2_23.spr"),
  data ⟨20,6,5,4,3⟩ (sparse% "work/n2_24.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n2_25.spr"),
  data ⟨22,7,5,4,3⟩ (sparse% "work/n2_26.spr"),
  data ⟨23,7,5,4,3⟩ (sparse% "work/n2_27.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n2_28.spr"),
  data ⟨18,6,4,3,3⟩ (sparse% "work/n2_29.spr"),
  data ⟨17,5,4,3,2⟩ (sparse% "work/n2_30.spr"),
  data ⟨19,6,4,3,3⟩ (sparse% "work/n2_31.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n2_32.spr"),
  data ⟨25,8,6,5,3⟩ (sparse% "work/n2_33.spr"),
  data ⟨63,11,15,8,4⟩ (sparse% "work/n2_34.spr"),
  data ⟨54,8,12,6,2⟩ (sparse% "work/n2_35.spr"),
  data ⟨55,8,13,6,2⟩ (sparse% "work/n2_36.spr"),
  data ⟨53,6,12,5,2⟩ (sparse% "work/n2_37.spr"),
  data ⟨51,6,12,5,2⟩ (sparse% "work/n2_38.spr"),
  data ⟨47,6,11,4,2⟩ (sparse% "work/n2_39.spr")⟩
theorem checked2 : Audit 2 19 cert2 := by
  constructor <;> decide +kernel
#print axioms checked2
end MF01.Fibre
