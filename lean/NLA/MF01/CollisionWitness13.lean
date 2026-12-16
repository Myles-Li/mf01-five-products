import NLA.MF01.CollisionTotals13

/-! The entire identity at weight 119. Every operand is either a verified
expression in the input or a verified homogeneous coefficient table. -/
namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

def opposite : Cell := ⟨119,12,12*(2^120)^1086249,true⟩

theorem opposite_ok {F : Type*} [Field F] [CharP F 13] (x : Ix → F) :
    Good (grade x) (2^120) opposite (-(x x7^17)) := by
  have hm : (grade x).mon 119 1086249 (x x7^17) :=
    ⟨0,0,0,0,0,17,rfl,rfl,by simp⟩
  have hs : ((12:ℕ):F)*(x x7^17)= -(x x7^17) := by
    rw [Nat.cast_ofNat]
    linear_combination x x7^17 * (LastGate.zero13 (F:=F))
  intro _
  rw [← hs]
  exact Terms.term 12 1086249 hm

noncomputable def witness : Cell :=
  let a := times (block9.cell 110) r10_9
  let b := times (block17.cell 102) r7_17
  let c := times (block18.cell 101) r7_18
  let d := times (block21.cell 98) t21
  let e := times (block25.cell 94) t25
  let y := times (block82.cell 37) t82
  plus (plus (plus (plus (plus (plus a b) c) d) e) y) opposite

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem checked : check 120 1086250 119 witness=true := by decide +kernel

end MF01.Seven.Big
