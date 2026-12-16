import NLA.MF01.Pack7
import Mathlib.Tactic.LinearCombination

/-! Generated certificates. The integer comparison is checked before
using characteristic seven, including the coefficient bounds. -/
namespace MF01.Sat7

open Terms19 Terms19.Pack7
variable {K : Type*} [Field K] [CharP K 7] (x : Terms19.Point K)
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

def feF0 : Terms := [
  (⟨0,0,1,1,0⟩,3),
  (⟨1,0,2,0,0⟩,1),
  (⟨3,0,0,1,0⟩,2),
  (⟨7,0,0,0,0⟩,4)]
def feF1 : Terms := [
  (⟨0,0,0,3,0⟩,4),
  (⟨0,0,4,0,0⟩,1),
  (⟨1,0,1,2,0⟩,4),
  (⟨2,0,2,1,0⟩,6),
  (⟨3,0,3,0,0⟩,1),
  (⟨4,0,0,2,0⟩,2),
  (⟨5,0,1,1,0⟩,6),
  (⟨6,0,2,0,0⟩,6),
  (⟨8,0,0,1,0⟩,5)]
def feF2 : Terms := [
  (⟨0,0,7,0,0⟩,1),
  (⟨7,0,2,2,0⟩,4),
  (⟨8,0,3,1,0⟩,5),
  (⟨9,0,0,3,0⟩,5),
  (⟨9,0,4,0,0⟩,5),
  (⟨10,0,1,2,0⟩,1),
  (⟨11,0,2,1,0⟩,5),
  (⟨12,0,3,0,0⟩,3),
  (⟨14,0,1,1,0⟩,6),
  (⟨21,0,0,0,0⟩,3)]
def fe0goal : Terms := [
  (⟨22,0,0,0,0⟩,1)]
def fe0m0 : Terms := [
  (⟨0,0,1,3,0⟩,1),
  (⟨0,0,5,0,0⟩,2),
  (⟨1,0,2,2,0⟩,3),
  (⟨2,0,3,1,0⟩,4),
  (⟨3,0,0,3,0⟩,2),
  (⟨4,0,1,2,0⟩,4),
  (⟨5,0,2,1,0⟩,5),
  (⟨6,0,3,0,0⟩,2),
  (⟨7,0,0,2,0⟩,5),
  (⟨8,0,1,1,0⟩,2),
  (⟨9,0,2,0,0⟩,4),
  (⟨11,0,0,1,0⟩,1)]
def fe0m1 : Terms := [
  (⟨0,0,2,1,0⟩,1),
  (⟨3,0,1,1,0⟩,5),
  (⟨6,0,0,1,0⟩,6),
  (⟨7,0,1,0,0⟩,4),
  (⟨10,0,0,0,0⟩,2)]
def fe0m2 : Terms := [
  (⟨1,0,0,0,0⟩,5)]
def fe0q : Terms := [
  (⟨0,0,2,4,0⟩,1),
  (⟨0,0,6,1,0⟩,1),
  (⟨1,0,3,3,0⟩,2),
  (⟨1,0,7,0,0⟩,1),
  (⟨2,0,4,2,0⟩,3),
  (⟨3,0,1,4,0⟩,4),
  (⟨3,0,5,1,0⟩,2),
  (⟨4,0,2,3,0⟩,6),
  (⟨5,0,3,2,0⟩,9),
  (⟨6,0,0,4,0⟩,4),
  (⟨6,0,4,1,0⟩,4),
  (⟨7,0,1,3,0⟩,11),
  (⟨7,0,5,0,0⟩,2),
  (⟨8,0,2,2,0⟩,20),
  (⟨9,0,3,1,0⟩,17),
  (⟨10,0,0,3,0⟩,9),
  (⟨10,0,4,0,0⟩,5),
  (⟨11,0,1,2,0⟩,15),
  (⟨12,0,2,1,0⟩,18),
  (⟨13,0,3,0,0⟩,7),
  (⟨14,0,0,2,0⟩,8),
  (⟨15,0,1,1,0⟩,10),
  (⟨16,0,2,0,0⟩,4),
  (⟨18,0,0,1,0⟩,2),
  (⟨22,0,0,0,0⟩,3)]
def fe0left : Pack7.Expr 22 := (.plus (.prod (.data 15 fe0m0) (.data 7 feF0)) (.plus (.prod (.data 10 fe0m1) (.data 12 feF1)) (.plus (.prod (.data 1 fe0m2) (.data 21 feF2)) (.prod (.data 0 [(⟨0,0,0,0,0⟩,6)]) (.data 22 fe0goal)))))
def fe0right : Pack7.Expr 22 := .prod (.data 0 [(⟨0,0,0,0,0⟩,7)]) (.data 22 fe0q)
lemma fe0check : Pack7.Expr.matchTest fe0left fe0right = true := by decide +kernel
theorem fe0sat (h0 : read x feF0 = 0)
    (h1 : read x feF1 = 0)
    (h2 : read x feF2 = 0) : read x fe0goal = 0 := by
  have h := Pack7.Expr.sound x fe0check
  have hz : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have hn : (6:K) ≠ 0 := by
    intro he
    have h1 : (1:K)=0 := by linear_combination hz - he
    exact one_ne_zero h1
  simp only [fe0left,fe0right,Pack7.Expr.applyAt,h0,h1,h2,mul_zero,zero_add] at h
  have hc (n : ℕ) : read x [(⟨0,0,0,0,0⟩,n)] = (n:K) := by simp [Pack7.read,mon]
  rw [hc,hc] at h
  norm_num at h
  rw [hz,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn

end MF01.Sat7
