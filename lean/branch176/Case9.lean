import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert9 : Table := ⟨
  data ⟨1,0,0,0,0⟩ (sparse% "work/n9_0.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n9_1.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n9_2.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n9_3.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n9_4.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n9_5.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n9_6.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n9_7.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n9_8.spr"),
  data ⟨10,3,2,2,1⟩ (sparse% "work/n9_9.spr"),
  data ⟨11,3,2,2,1⟩ (sparse% "work/n9_10.spr"),
  data ⟨12,4,3,2,2⟩ (sparse% "work/n9_11.spr"),
  data ⟨13,4,3,2,2⟩ (sparse% "work/n9_12.spr"),
  data ⟨14,4,3,2,2⟩ (sparse% "work/n9_13.spr"),
  data ⟨15,5,3,3,2⟩ (sparse% "work/n9_14.spr"),
  data ⟨16,5,4,3,2⟩ (sparse% "work/n9_15.spr"),
  data ⟨1,0,0,0,0⟩ (sparse% "work/n9_16.spr"),
  data ⟨2,0,0,0,0⟩ (sparse% "work/n9_17.spr"),
  data ⟨3,1,0,0,0⟩ (sparse% "work/n9_18.spr"),
  data ⟨4,1,1,0,0⟩ (sparse% "work/n9_19.spr"),
  data ⟨5,1,1,1,0⟩ (sparse% "work/n9_20.spr"),
  data ⟨6,2,1,1,1⟩ (sparse% "work/n9_21.spr"),
  data ⟨7,2,1,1,1⟩ (sparse% "work/n9_22.spr"),
  data ⟨8,2,2,1,1⟩ (sparse% "work/n9_23.spr"),
  data ⟨20,6,5,4,3⟩ (sparse% "work/n9_24.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n9_25.spr"),
  data ⟨22,7,5,4,3⟩ (sparse% "work/n9_26.spr"),
  data ⟨23,7,5,4,3⟩ (sparse% "work/n9_27.spr"),
  data ⟨9,3,2,1,1⟩ (sparse% "work/n9_28.spr"),
  data ⟨18,6,4,3,3⟩ (sparse% "work/n9_29.spr"),
  data ⟨17,5,4,3,2⟩ (sparse% "work/n9_30.spr"),
  data ⟨19,6,4,3,3⟩ (sparse% "work/n9_31.spr"),
  data ⟨21,7,5,4,3⟩ (sparse% "work/n9_32.spr"),
  data ⟨25,8,6,5,3⟩ (sparse% "work/n9_33.spr"),
  data ⟨65,11,15,8,4⟩ (sparse% "work/n9_34.spr"),
  data ⟨56,8,13,6,2⟩ (sparse% "work/n9_35.spr"),
  data ⟨56,8,13,6,2⟩ (sparse% "work/n9_36.spr"),
  data ⟨55,6,12,5,2⟩ (sparse% "work/n9_37.spr"),
  data ⟨53,6,12,5,2⟩ (sparse% "work/n9_38.spr"),
  data ⟨49,6,11,4,2⟩ (sparse% "work/n9_39.spr")⟩
theorem checked9 : Audit 9 16 cert9 := by
  constructor <;> decide +kernel
#print axioms checked9
end MF01.Fibre
