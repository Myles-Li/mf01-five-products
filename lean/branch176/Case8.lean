import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert8 : Table := ⟨
  data ⟨1,0,0,0,0⟩ (sparse% "work/n8_0.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n8_1.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n8_2.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n8_3.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n8_4.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n8_5.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n8_6.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n8_7.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n8_8.spr"),
  data ⟨10,3,2,2,1⟩ (sparse% "work/n8_9.spr"),
  data ⟨11,3,2,2,1⟩ (sparse% "work/n8_10.spr"),
  data ⟨12,4,3,2,2⟩ (sparse% "work/n8_11.spr"),
  data ⟨13,4,3,2,2⟩ (sparse% "work/n8_12.spr"),
  data ⟨14,4,3,2,2⟩ (sparse% "work/n8_13.spr"),
  data ⟨15,5,3,3,2⟩ (sparse% "work/n8_14.spr"),
  data ⟨16,5,4,3,2⟩ (sparse% "work/n8_15.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/n8_16.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n8_17.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n8_18.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n8_19.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n8_20.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n8_21.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n8_22.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n8_23.spr"),
  data ⟨20,6,5,4,3⟩ (sparse% "work/n8_24.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n8_25.spr"),
  data ⟨22,7,5,4,3⟩ (sparse% "work/n8_26.spr"),
  data ⟨23,7,5,4,3⟩ (sparse% "work/n8_27.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n8_28.spr"),
  data ⟨18,6,4,3,3⟩ (sparse% "work/n8_29.spr"),
  data ⟨17,5,4,3,2⟩ (sparse% "work/n8_30.spr"),
  data ⟨19,6,4,3,3⟩ (sparse% "work/n8_31.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n8_32.spr"),
  data ⟨25,8,6,5,3⟩ (sparse% "work/n8_33.spr"),
  data ⟨65,11,15,8,4⟩ (sparse% "work/n8_34.spr"),
  data ⟨57,8,12,6,2⟩ (sparse% "work/n8_35.spr"),
  data ⟨58,8,13,6,2⟩ (sparse% "work/n8_36.spr"),
  data ⟨56,6,12,5,2⟩ (sparse% "work/n8_37.spr"),
  data ⟨54,6,12,5,2⟩ (sparse% "work/n8_38.spr"),
  data ⟨50,6,11,4,2⟩ (sparse% "work/n8_39.spr")⟩
theorem checked8 : Audit 8 16 cert8 := by
  constructor <;> decide +kernel
#print axioms checked8
end MF01.Fibre
