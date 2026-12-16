import NLA.MF01.JetExpr19

open Polynomial
namespace MF01.JetRadix
open Expr
abbrev Seq := List Terms

def cut (i : ℕ) : Terms → Terms
  | [] => []
  | (u,c)::us => if u.t=i then ({u with t:=0},c)::cut i us else cut i us

def row (f g : Seq) (n : ℕ) : ℕ → Expr n
  | 0 => leaf n []
  | i+1 => if h : i ≤ n then
    add ((Nat.add_sub_of_le h) ▸ mul (leaf i (f.getD i [])) (leaf (n-i) (g.getD (n-i) [])))
      (row f g n i)
    else leaf n []

def part (f g : Seq) (n : ℕ) := row f g n (n+1)
def coeffs (i : ℕ) (f : Seq) := f.map (cut i)
def scalar (i : ℕ) (c : ℤ) := leaf 0 [(⟨i,0,0,0⟩,c)]
def scale {n : ℕ} (i : ℕ) (c : ℤ) (v : Expr n) : Expr n := mul v (scalar i c)

variable {R : Type*} [CommRing R] (z a b : R)

lemma eval_cut (f : Terms) (i : ℕ) :
    eval z a b (cut i f) = C ((eval z a b f).coeff i) := by
  induction f with
  | nil => simp [cut,eval]
  | cons p f ih =>
    obtain ⟨u,c⟩ := p
    rw [cut,eval,coeff_add,coeff_monomial,map_add]
    split
    · rw [eval,ih,monomial_zero_left]
      rfl
    · rw [ih,map_zero,zero_add]

noncomputable def apply (f : Seq) (n : ℕ) := eval z a b (f.getD n [])

lemma apply_coeffs (f : Seq) (i n : ℕ) :
    apply z a b (coeffs i f) n=C ((apply z a b f n).coeff i) := by
  unfold apply coeffs
  by_cases hn : n<f.length
  · simp [List.getD,hn,eval_cut]
  simp [List.getD,List.getElem?_eq_none (not_lt.mp hn),List.getElem?_eq_none
    (show (f.map (cut i)).length ≤ n by simpa using not_lt.mp hn),eval]

lemma eval_scalar (i : ℕ) (c : ℤ) :
    atPoint z a b (scalar i c) = C (c:R)*X^i := by
  simp [scalar,atPoint,eval,val,← C_mul_X_pow_eq_monomial]

lemma eval_scale {n : ℕ} (i : ℕ) (c : ℤ) (v : Expr n) :
    atPoint z a b (scale i c v) = atPoint z a b v*(C (c:R)*X^i) := by
  rw [scale,atPoint,eval_scalar]

lemma cast_val {n m : ℕ} (e : Expr n) (h : n=m) :
    atPoint z a b (h ▸ e : Expr m) = atPoint z a b e := by subst m;rfl

lemma eval_row (f g : Seq) (n j : ℕ) (hj : j ≤ n+1) :
    atPoint z a b (row f g n j) =
      ∑ i ∈ Finset.range j, apply z a b f i * apply z a b g (n-i) := by
  induction j with
  | zero => simp [row,atPoint,eval]
  | succ i ih =>
    rw [row,dif_pos (by omega),atPoint,cast_val,atPoint,atPoint,atPoint,ih (by omega),
      Finset.sum_range_succ,add_comm]
    rfl

lemma eval_part (f g : Seq) (n : ℕ) :
    atPoint z a b (part f g n) =
      ∑ i ∈ Finset.range (n+1), apply z a b f i * apply z a b g (n-i) :=
  eval_row z a b f g n (n+1) le_rfl

end MF01.JetRadix
