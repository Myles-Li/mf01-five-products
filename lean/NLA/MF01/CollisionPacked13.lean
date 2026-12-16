import NLA.MF01.CollisionEstimate13

namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable def r3_0 : Cell := ⟨0,1,powerDigit 3 0,true⟩
noncomputable def r3_1 : Cell := ⟨0,0,powerDigit 3 1,true⟩
noncomputable def r3_2 : Cell := ⟨2,3,powerDigit 3 2,true⟩
noncomputable def r3_3 : Cell := ⟨3,3,powerDigit 3 3,true⟩
noncomputable def r3_4 : Cell := ⟨4,6,powerDigit 3 4,true⟩
noncomputable def r3_5 : Cell := ⟨5,9,powerDigit 3 5,true⟩
noncomputable def r3_6 : Cell := ⟨6,13,powerDigit 3 6,true⟩
noncomputable def r3_7 : Cell := ⟨7,18,powerDigit 3 7,true⟩
noncomputable def r3_8 : Cell := ⟨8,21,powerDigit 3 8,true⟩
noncomputable def r3_9 : Cell := ⟨9,28,powerDigit 3 9,true⟩
theorem bundleLow :
    report p3_0=r3_0 ∧
    report p3_1=r3_1 ∧
    report p3_2=r3_2 ∧
    report p3_3=r3_3 ∧
    report p3_4=r3_4 ∧
    report p3_5=r3_5 ∧
    report p3_6=r3_6 ∧
    report p3_7=r3_7 ∧
    report p3_8=r3_8 ∧
    report p3_9=r3_9 := by decide +kernel
theorem read_p3_0 : report p3_0=r3_0 := bundleLow.1
theorem read_p3_1 : report p3_1=r3_1 := bundleLow.2.1
theorem read_p3_2 : report p3_2=r3_2 := bundleLow.2.2.1
theorem read_p3_3 : report p3_3=r3_3 := bundleLow.2.2.2.1
theorem read_p3_4 : report p3_4=r3_4 := bundleLow.2.2.2.2.1
theorem read_p3_5 : report p3_5=r3_5 := bundleLow.2.2.2.2.2.1
theorem read_p3_6 : report p3_6=r3_6 := bundleLow.2.2.2.2.2.2.1
theorem read_p3_7 : report p3_7=r3_7 := bundleLow.2.2.2.2.2.2.2.1
theorem read_p3_8 : report p3_8=r3_8 := bundleLow.2.2.2.2.2.2.2.2.1
theorem read_p3_9 : report p3_9=r3_9 := bundleLow.2.2.2.2.2.2.2.2.2
noncomputable def r10_9 : Cell := ⟨9,2310,powerDigit 10 9,true⟩
noncomputable def r10_10 : Cell := ⟨10,4377,powerDigit 10 10,true⟩
noncomputable def r10_11 : Cell := ⟨11,8160,powerDigit 10 11,true⟩
noncomputable def r10_13 : Cell := ⟨13,25170,powerDigit 10 13,true⟩
theorem bundleTen :
    report p10_9=r10_9 ∧
    report p10_10=r10_10 ∧
    report p10_11=r10_11 ∧
    report p10_13=r10_13 := by decide +kernel
theorem read_p10_9 : report p10_9=r10_9 := bundleTen.1
theorem read_p10_10 : report p10_10=r10_10 := bundleTen.2.1
theorem read_p10_11 : report p10_11=r10_11 := bundleTen.2.2.1
theorem read_p10_13 : report p10_13=r10_13 := bundleTen.2.2.2
noncomputable def r7_4 : Cell := ⟨4,28,powerDigit 7 4,true⟩
noncomputable def r7_5 : Cell := ⟨5,49,powerDigit 7 5,true⟩
noncomputable def r7_6 : Cell := ⟨6,105,powerDigit 7 6,true⟩
noncomputable def r7_7 : Cell := ⟨7,196,powerDigit 7 7,true⟩
noncomputable def r7_8 : Cell := ⟨8,350,powerDigit 7 8,true⟩
noncomputable def r7_9 : Cell := ⟨9,616,powerDigit 7 9,true⟩
noncomputable def r7_10 : Cell := ⟨10,1001,powerDigit 7 10,true⟩
noncomputable def r7_11 : Cell := ⟨11,1624,powerDigit 7 11,true⟩
noncomputable def r7_12 : Cell := ⟨12,2485,powerDigit 7 12,true⟩
noncomputable def r7_13 : Cell := ⟨13,3724,powerDigit 7 13,true⟩
noncomputable def r7_14 : Cell := ⟨14,5384,powerDigit 7 14,true⟩
noncomputable def r7_15 : Cell := ⟨15,7560,powerDigit 7 15,true⟩
noncomputable def r7_16 : Cell := ⟨16,10325,powerDigit 7 16,true⟩
noncomputable def r7_17 : Cell := ⟨17,13678,powerDigit 7 17,true⟩
noncomputable def r7_18 : Cell := ⟨18,17682,powerDigit 7 18,true⟩
theorem bundleSeven :
    report p7_4=r7_4 ∧
    report p7_5=r7_5 ∧
    report p7_6=r7_6 ∧
    report p7_7=r7_7 ∧
    report p7_8=r7_8 ∧
    report p7_9=r7_9 ∧
    report p7_10=r7_10 ∧
    report p7_11=r7_11 ∧
    report p7_12=r7_12 ∧
    report p7_13=r7_13 ∧
    report p7_14=r7_14 ∧
    report p7_15=r7_15 ∧
    report p7_16=r7_16 ∧
    report p7_17=r7_17 ∧
    report p7_18=r7_18 := by decide +kernel
theorem read_p7_4 : report p7_4=r7_4 := bundleSeven.1
theorem read_p7_5 : report p7_5=r7_5 := bundleSeven.2.1
theorem read_p7_6 : report p7_6=r7_6 := bundleSeven.2.2.1
theorem read_p7_7 : report p7_7=r7_7 := bundleSeven.2.2.2.1
theorem read_p7_8 : report p7_8=r7_8 := bundleSeven.2.2.2.2.1
theorem read_p7_9 : report p7_9=r7_9 := bundleSeven.2.2.2.2.2.1
theorem read_p7_10 : report p7_10=r7_10 := bundleSeven.2.2.2.2.2.2.1
theorem read_p7_11 : report p7_11=r7_11 := bundleSeven.2.2.2.2.2.2.2.1
theorem read_p7_12 : report p7_12=r7_12 := bundleSeven.2.2.2.2.2.2.2.2.1
theorem read_p7_13 : report p7_13=r7_13 := bundleSeven.2.2.2.2.2.2.2.2.2.1
theorem read_p7_14 : report p7_14=r7_14 := bundleSeven.2.2.2.2.2.2.2.2.2.2.1
theorem read_p7_15 : report p7_15=r7_15 := bundleSeven.2.2.2.2.2.2.2.2.2.2.2.1
theorem read_p7_16 : report p7_16=r7_16 := bundleSeven.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem read_p7_17 : report p7_17=r7_17 := bundleSeven.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem read_p7_18 : report p7_18=r7_18 := bundleSeven.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end MF01.Seven.Big
