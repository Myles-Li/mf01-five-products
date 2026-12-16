import NLA.MF01.Blocks7
import Mathlib.Tactic.LinearCombination

/-! Packed certificates of truncated series. Every column retains its own
weight index. Padding is represented by the empty list. -/
namespace MF01.Whole7
open Terms19 (Point unit)
abbrev Vec := List (List (List Block))
abbrev Raw := Expr
def layer (v : Vec) (i : ℕ) : Raw i := planes i (v.getD i [])
def const (n : ℤ) : Raw 0 := .leaf 0 [(⟨0,0,0,0,0⟩,n)]
def timesN {i : ℕ} (n : ℤ) (a : Raw i) : Raw i := .mul a (const n)

def term (a b : Vec) (i j : ℕ) : Raw i :=
  if hj : j ≤ i then Nat.add_sub_of_le hj ▸
    (Expr.mul (layer a j) (layer b (i-j)) : Raw (j+(i-j)))
  else .leaf i []

def partialConv (a b : Vec) (i : ℕ) : ℕ → Raw i
  | 0 => .leaf i []
  | n+1 => .add (partialConv a b i n) (term a b i n)

def conv (a b : Vec) (i : ℕ) := partialConv a b i (i+1)
def combine (a b : Vec) (i : ℕ) : Raw i := .add (conv a a i) (timesN (-1) (layer b i))

def squareTest (s p g : Vec) (n : ℕ) :=
  (List.range (n+1)).all fun i => Expr.fast 610 (combine s p i) (layer g i)

variable {K : Type*} [Field K] (x : Terms19.Point K)
noncomputable def atV (v : Vec) (i : ℕ) := (layer v i).atPoint x

lemma atV_high {v : Vec} {i : ℕ} (hi : v.length ≤ i) : atV x v i = 0 := by
  rw [atV,layer,List.getD,List.getElem?_eq_none hi];rfl

lemma layer_val (v : Vec) (i : ℕ) : (layer v i).atPoint x = atV x v i := rfl

lemma times_val {i : ℕ} (a : Raw i) (n : ℤ) :
    (timesN n a).atPoint x = a.atPoint x * n := by
  simp [timesN,const,Expr.atPoint,eval,val]

lemma term_val (a b : Vec) {i j : ℕ} (hj : j ≤ i) :
    (term a b i j).atPoint x = atV x a j * atV x b (i-j) := by
  simp only [term,dif_pos hj]
  have aux (k : ℕ) (he : j+k=i) :
      Expr.atPoint x (he ▸ (Expr.mul (layer a j) (layer b k)) : Raw i) =
        atV x a j * atV x b k := by
    subst i
    rfl
  exact aux (i-j) (Nat.add_sub_of_le hj)

lemma conv_val (a b : Vec) (i : ℕ) :
    (conv a b i).atPoint x =
    ∑ j ∈ Finset.range (i+1), atV x a j * atV x b (i-j) := by
  suffices ∀ k ≤ i+1, (partialConv a b i k).atPoint x =
    ∑ j ∈ Finset.range k, atV x a j * atV x b (i-j) from this _ le_rfl
  intro k
  induction k with
  | zero => intro;rw [Finset.sum_range_zero];rfl
  | succ k ih =>
    intro hk
    rw [partialConv,Expr.atPoint,ih (by omega),term_val x a b (by omega),Finset.sum_range_succ]

theorem squareTest_sound {s p g : Vec} {n : ℕ}
    (h : squareTest s p g n = true) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range (i+1), atV x s j * atV x s (i-j)) - atV x p i = atV x g i := by
  have he := Expr.fast_sound x ((List.all_eq_true.mp h) i (List.mem_range.mpr (by omega)))
  rw [combine,Expr.atPoint,conv_val,times_val,layer_val,layer_val] at he
  simpa only [Int.cast_neg,Int.cast_one,mul_neg_one,sub_eq_add_neg] using he

end MF01.Whole7
