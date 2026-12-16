import NLA.MF01.DigitExpr13
import NLA.MF01.LastFlow

/-! In the collision chart with zero linear coefficient, all five
necessary equations are polynomial circuits in the coefficients of U.
The independent parameter θ has no influence on these five rows. -/
open Polynomial
namespace MF01.Seven
open Digits13.Weighted Digits13.Weighted.Expr LastGate

variable {α : Type} (l : List (Expr α))

def low (i : ℕ) := if i≤16 then atPow l 7 i else 0
def middle (n : ℕ) :=
  addFirst (fun i => low l i*low l (20+n-i)) (20+n+1)
def high (n : ℕ) := addFirst (fun i => middle l i*atPow l 3 (n-i)) (n+1)

variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} {l : List (Expr α)}
  {x : α → F} {r : Core F a b}

structure Input (r : Core F a b) (x : α → F) (l : List (Expr α)) : Prop where
  zero : r.d=0
  first : r.top.coeff 1=0
  lim : r.top.natDegree≤7
  eqn : series x l=r.top

namespace Input
variable (h : Input r x l)
include h

omit [CharP F 13] in
lemma half : halfLift r.top r.d=0 := by simp [halfLift,h.first,h.zero]

lemma low_eq (i : ℕ) : ev x (low l i)=(reflect 16 r.S).coeff i := by
  unfold low
  split
  · rename_i hi
    rw [eval_atPow,h.eqn,coeff_reflect,r.s_coeff (by omega),h.half]
    simp [show i≠19 by omega]
  rename_i hi
  rw [ev_zero,coeff_eq_zero_of_natDegree_lt (r.flow.deg.trans_lt (by omega))]

lemma middle_eq (n : ℕ) : ev x (middle l n)=r.gap.coeff n := by
  have he : ((reflect 16 r.S)^2).coeff (20+n)=r.gap.coeff n := by
    have hh : (reflect 16 r.S)^2=r.top + C r.θ*X^19+r.gap*X^20 := by
      rw [r.flow.sqr,h.zero,zero_pow (by decide : 13≠0),map_zero]
      ring
    rw [hh,coeff_add,coeff_add,coeff_C_mul_X_pow,if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt (h.lim.trans_lt (by omega)),
      show 20+n=n+20 by omega,coeff_mul_X_pow,zero_add,zero_add]
  rw [← he,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (reflect 16 r.S).coeff i*(reflect 16 r.S).coeff j),middle,eval_first]
  simp only [ev_mul,h.low_eq]

lemma high_eq (n : ℕ) : ev x (high l n)=r.divG.coeff n := by
  change _=(r.gap*r.top^3).coeff n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => r.gap.coeff i*(r.top^3).coeff j),high,eval_first]
  simp only [ev_mul,h.middle_eq,eval_atPow,h.eqn]

theorem five : ev x (atPow l 10 9)=0 ∧ ev x (atPow l 7 17)=0 ∧
    ev x (atPow l 7 18)=0 ∧ ev x (middle l 1)=0 ∧ ev x (high l 5)=0 := by
  obtain ⟨h9,h17,h18,-⟩ := r.root_tests
  rw [h.half,zero_mul] at h17 h18
  simp only [eval_atPow,h.eqn,h.middle_eq,h.high_eq]
  exact ⟨h9,h17,h18,by rw [r.gap_next,h.first,mul_zero,zero_mul],r.quotient_tests.2⟩

end Input
end MF01.Seven
