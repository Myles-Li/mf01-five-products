import Rows176
namespace MF01.Fibre
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]
def badPoint (F : Type*) [Field F] : Pt F := ⟨12,1,9,6,8⟩
def points (F : Type*) [Field F] : ℕ → F
  | 0 => 1
  | 1 => 1
  | 2 => 11
  | 3 => 10
  | 4 => 2
  | 5 => 2
  | 6 => 5
  | 7 => 12
  | 8 => 5
  | 9 => 4
  | 10 => 4
  | 11 => 11
  | 12 => 8
  | 13 => 7
  | 14 => 8
  | 15 => 3
  | 16 => 8
  | _ => 0
def pointb (F : Type*) [Field F] : ℕ → F
  | 0 => 1
  | 1 => 7
  | 2 => 7
  | 3 => 8
  | 4 => 5
  | 5 => 1
  | 6 => 0
  | 7 => 11
  | 8 => 9
  | _ => 0
def pointl (F : Type*) [Field F] : ℕ → F
  | 0 => 7
  | 1 => 5
  | 2 => 12
  | 3 => 5
  | _ => 0

theorem survives (F : Type*) [Field F] [CharP F 13] :
    Eqns 7 (badPoint F) (points F) (pointb F) (pointl F) := by
  have hn : (13:F)=0 := by simpa using CharP.cast_eq_zero F 13
  constructor
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 246 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 6290 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 119241 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 382405 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 4905448 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 15615 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 102492 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 68143 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 2468 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 2468 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 1705 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 1828 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 691340711683349 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 315942705237836104 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 8068637446019122185 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 152914195312975648756 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 0 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 322 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 638 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 1041 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 1177 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 959 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 613 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 1262 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 224250384173610323689 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 147452307401825966319 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 113 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 201 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 26 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 10793720807618086578072 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 839669639104393944500 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 32274154732241228768 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 317 * hn
  · simp only [badPoint,points,pointb,pointl,Nat.cast_ofNat]
    linear_combination 17716 * hn

theorem nonzero (F : Type*) [Field F] [CharP F 13] :
    (badPoint F).z≠0 ∧ (badPoint F).g≠0 ∧ (badPoint F).z+1=0 := by
  have hg := (CharP.cast_eq_zero_iff F 13 8).not.mpr (by decide)
  simp [badPoint,neg12,show (8:F)≠0 by simpa using hg]
#print axioms survives
#print axioms nonzero
end MF01.Fibre
