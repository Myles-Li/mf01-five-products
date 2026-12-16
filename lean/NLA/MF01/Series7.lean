import NLA.MF01.Pack7
import Mathlib.Tactic.LinearCombination

/-! Packed certificates of truncated series. Every column retains its own
weight index. Padding is represented by the empty list. -/
namespace MF01.Sat7
open Terms19 Terms19.Pack7
abbrev Vec := List Terms
abbrev Raw := Pack7.Expr
def layer (v : Vec) (i : ℕ) : Raw i := .data i (v.getD i [])
def const (n : ℕ) : Raw 0 := .data 0 [(⟨0,0,0,0,0⟩,n)]
def timesN {i : ℕ} (n : ℕ) (a : Raw i) : Raw i := .prod a (const n)

def term (a b : Vec) (i j : ℕ) : Raw i :=
  if hj : j ≤ i then Nat.add_sub_of_le hj ▸
    (Pack7.Expr.prod (layer a j) (layer b (i-j)) : Raw (j+(i-j)))
  else .data i []

def partialConv (a b : Vec) (i : ℕ) : ℕ → Raw i
  | 0 => .data i []
  | n+1 => .plus (partialConv a b i n) (term a b i n)

def conv (a b : Vec) (i : ℕ) := partialConv a b i (i+1)
def combine (a b : Vec) (i : ℕ) : Raw i := .plus (conv a a i) (timesN 6 (layer b i))

def checkMod {i : ℕ} (a b : Raw i) (q : Terms) :=
  Pack7.Expr.matchTest a (.plus b (timesN 7 (.data i q)))

def squareTest (s p g q : Vec) (n : ℕ) :=
  (List.range (n+1)).all fun i => checkMod (combine s p i) (layer g i) (q.getD i [])

variable {K : Type*} [Field K] (x : Terms19.Point K)

def atV (v : Vec) (i : ℕ) := Pack7.read x (v.getD i [])

lemma atV_high {v : Vec} {i : ℕ} (hi : v.length ≤ i) : atV x v i = 0 := by
  rw [atV,List.getD,List.getElem?_eq_none hi];rfl

lemma layer_val (v : Vec) (i : ℕ) : (layer v i).applyAt x = atV x v i := rfl

lemma times_val {i : ℕ} (a : Raw i) (n : ℕ) :
    (timesN n a).applyAt x = a.applyAt x * n := by
  simp [timesN,const,Pack7.Expr.applyAt,Pack7.read,mon]

lemma term_val (a b : Vec) {i j : ℕ} (hj : j ≤ i) :
    (term a b i j).applyAt x = atV x a j * atV x b (i-j) := by
  simp only [term,dif_pos hj]
  have aux (k : ℕ) (he : j+k=i) :
      Pack7.Expr.applyAt x (he ▸ (Pack7.Expr.prod (layer a j) (layer b k)) : Raw i) =
        atV x a j * atV x b k := by
    subst i
    rfl
  exact aux (i-j) (Nat.add_sub_of_le hj)

lemma conv_val (a b : Vec) (i : ℕ) :
    (conv a b i).applyAt x =
    ∑ j ∈ Finset.range (i+1), atV x a j * atV x b (i-j) := by
  suffices ∀ k ≤ i+1, (partialConv a b i k).applyAt x =
    ∑ j ∈ Finset.range k, atV x a j * atV x b (i-j) from this _ le_rfl
  intro k
  induction k with
  | zero => intro;rw [Finset.sum_range_zero];rfl
  | succ k ih =>
    intro hk
    rw [partialConv,Pack7.Expr.applyAt,ih (by omega),term_val x a b (by omega),Finset.sum_range_succ]

variable [CharP K 7]

lemma checkMod_sound {i : ℕ} {a b : Raw i} {q : Terms} (h : checkMod a b q = true) :
    a.applyAt x = b.applyAt x := by
  have he := Pack7.Expr.sound x h
  rw [Pack7.Expr.applyAt,times_val,CharP.cast_eq_zero K 7,mul_zero,add_zero] at he
  exact he

theorem squareTest_sound {s p g q : Vec} {n : ℕ}
    (h : squareTest s p g q n = true) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range (i+1), atV x s j * atV x s (i-j)) - atV x p i = atV x g i := by
  have he := checkMod_sound x ((List.all_eq_true.mp h) i (List.mem_range.mpr (by omega)))
  rw [combine,Pack7.Expr.applyAt,conv_val,times_val,layer_val,layer_val] at he
  have hz : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  norm_num at he
  linear_combination he - atV x p i * hz

end MF01.Sat7
