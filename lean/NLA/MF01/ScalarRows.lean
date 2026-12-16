import NLA.MF01.Packed

/-! One equation at a time for certificates with three free parameters. -/

open Polynomial

namespace MF01.ScalarRows

abbrev T := TriPoly.T
abbrev Expr := List (T × T)
abbrev Series := List T

def c (a : ℤ) : T := [[[a]]]

noncomputable def value (t u v : ℝ) (a : T) : ℝ := (TriPoly.poly t u a).eval v

noncomputable def val (t u v : ℝ) (l : Expr) : ℝ := value t u v (TriPoly.dot l)

noncomputable def poly (t u v : ℝ) : Series → ℝ[X]
  | [] => 0
  | a::xs => C (value t u v a) + X * poly t u v xs

def term (a : T) : Expr := [(c 1,a)]

def conv (a b : Series) (n : ℕ) : ℕ → Expr
  | 0 => []
  | i+1 => (a.getD i [],b.getD (n-i) []) :: conv a b n i

def row (a b : Series) (n : ℕ) : Expr := conv a b n (n+1)

variable (t u v : ℝ)

@[simp] lemma value_c (a : ℤ) : value t u v (c a) = (a:ℝ) := by
  simp [value,c,TriPoly.poly,BiPoly.poly,ZPoly.poly]

@[simp] lemma val_nil : val t u v [] = 0 := by
  simp [val,value,TriPoly.dot,TriPoly.poly]

@[simp] lemma val_cons (a b : T) (l : Expr) :
    val t u v ((a,b)::l) = value t u v a * value t u v b + val t u v l := by
  simp only [val,value,TriPoly.dot,TriPoly.poly_add,TriPoly.poly_mul,eval_add,eval_mul]

@[simp] lemma val_append (l m : Expr) :
    val t u v (l++m) = val t u v l + val t u v m := by
  induction l with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    rw [List.cons_append,val_cons,val_cons,ih,add_assoc]

@[simp] lemma val_term (a : T) : val t u v (term a) = value t u v a := by
  simp [term]

lemma checked {l : Expr} {r : ℤ} (h : TriPoly.checkDot r l = true) :
    val t u v l = 0 := by
  rw [val,value,TriPoly.poly_zero t u (TriPoly.checkDot_sound h),eval_zero]

lemma poly_coeff (a : Series) (n : ℕ) :
    (poly t u v a).coeff n = value t u v (a.getD n []) := by
  induction a generalizing n with
  | nil => simp [poly,value,List.getD,TriPoly.poly]
  | cons x xs ih =>
    cases n with
    | zero => simp [poly,List.getD]
    | succ n =>
      rw [poly,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

lemma degree_le {a : Series} {d : ℕ} (h : a.length ≤ d+1) :
    (poly t u v a).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [poly_coeff,List.getD,List.getElem?_eq_none (by omega)]
  simp [value,TriPoly.poly]

lemma val_conv (a b : Series) (n i : ℕ) :
    val t u v (conv a b n i) = ∑ k ∈ Finset.range i,
      (poly t u v a).coeff k * (poly t u v b).coeff (n-k) := by
  induction i with
  | zero => simp [conv]
  | succ i ih =>
    rw [conv,val_cons,ih,Finset.sum_range_succ,poly_coeff,poly_coeff,add_comm]

@[simp] lemma val_row (a b : Series) (n : ℕ) :
    val t u v (row a b n) = (poly t u v a * poly t u v b).coeff n := by
  rw [row,val_conv,coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (poly t u v a).coeff i * (poly t u v b).coeff j) n).symm

end MF01.ScalarRows
