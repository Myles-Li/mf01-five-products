import NLA.MF01.CollisionPredict13

namespace MF01.Seven.Big
open Digits13.Weighted

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private noncomputable def digits : ℕ × ℕ × ℕ := tripleDigits
noncomputable def t21 : Cell := ⟨21,13629546,digits.1,true⟩
noncomputable def t25 : Cell := ⟨25,381294781,digits.2.1,true⟩
noncomputable def t82 : Cell := ⟨82,66621926453862638586466327083768,digits.2.2,true⟩

theorem packed_rows : c_g1=t21 ∧ c_h5=t25 ∧ c_delta=t82 := by decide +kernel

end MF01.Seven.Big
