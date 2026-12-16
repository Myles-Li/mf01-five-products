import NLA.MF01.CollisionRows13

/-! Compute all three columns from U in the degree-seven collision chart.
Only a nonzero homogeneous pair is assumed at the last gate. -/
open Polynomial
namespace MF01.Seven
open Digits13.Weighted Digits13.Weighted.Expr LastGate

variable {α : Type} (l : List (Expr α))

def firstCol (i : ℕ) := -(2*atPow l 10 (i+8))
def secondCol (i : ℕ) := high l (i+4)
def shortL (i : ℕ) := if i<4 then high l i else 0
def sqL (n : ℕ) := addFirst (fun i => shortL l i*shortL l (n-i)) (n+1)
def thirdCol (n : ℕ) := addFirst (fun i => sqL l i*atPow l 3 (n-i)) (n+1)
def determinant :=
  let j := firstCol l
  let e := secondCol l
  let q := thirdCol l
  (e 2*q 3-q 2*e 3)*j 5+(q 2*j 3-j 2*q 3)*e 5+(j 2*e 3-e 2*j 3)*q 5

variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} {l : List (Expr α)}
  {x : α → F} {r : Core F a b}

namespace Input
variable (h : Input r x l)
include h

lemma first_eq (i : ℕ) : ev x (firstCol l i)=jCoeff r.top r.d i := by
  simp [firstCol,eval_atPow,h.eqn,jCoeff,correction,h.first,h.half]

lemma short_eq (i : ℕ) : ev x (shortL l i)=(reflect 4 r.L).coeff i := by
  unfold shortL
  split
  · rename_i hi
    rw [h.high_eq,r.div_low hi,coeff_reflect,revAt_le hi.le]
  rename_i hi
  by_cases he : i=4
  · subst i
    rw [ev_zero,coeff_reflect,revAt_le (by decide : 4≤4)]
    exact r.prog.zeroL.symm
  rw [ev_zero,coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    (max_lt (by omega) (r.prog.degL.trans_lt (by omega))))]

lemma sq_eq (n : ℕ) : ev x (sqL l n)=((reflect 4 r.L)^2).coeff n := by
  rw [sqL,eval_first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (reflect 4 r.L).coeff i*(reflect 4 r.L).coeff j)]
  simp only [ev_mul,h.short_eq]

lemma third_eq (n : ℕ) : ev x (thirdCol l n)=(tailQ r.top r.d r.θ).coeff n := by
  rw [thirdCol,eval_first,tailQ,r.h_eq,r.l_trunc,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((reflect 4 r.L)^2).coeff i*(r.top^3).coeff j)]
  simp only [ev_mul,h.sq_eq,eval_atPow,h.eqn]

theorem det : ev x (determinant l)=0 := by
  have hs : slope r.top=0 := by
    rw [slope,pow_succ,sq,next_product,next_product,const_product,h.first]
    ring
  obtain ⟨s,t,hn,h2,h3,h5⟩ := r.tail_tests
  rw [hs,zero_mul,add_zero] at h5
  have hd := det_zero hn h2 h3 ((mul_eq_zero.mp h5).resolve_left two_unit13)
  simp only [det3,tailRow,r.h_eq] at hd
  simp only [determinant,ev_add,ev_mul,ev_sub,h.first_eq,secondCol,h.high_eq,h.third_eq]
  exact hd

end Input
end MF01.Seven
