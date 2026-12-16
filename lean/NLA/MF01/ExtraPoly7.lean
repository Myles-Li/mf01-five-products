import NLA.MF01.ExtraRing7

/-! Arithmetic of univariate polynomials with coefficients in the small
quotient, retaining the degree indexing of the original problem. -/
open Polynomial
namespace MF01.Extra7

abbrev P := List J
def add : P → P → P
  | [],b => b
  | a,[] => a
  | x::a,y::b => x.plus y :: add a b

def mul : P → P → P
  | [],_ => []
  | x::a,b => add (b.map x.prod) (J.num 0 :: mul a b)

def pow (x : P) : ℕ → P
  | 0 => [J.num 1]
  | n+1 => mul x (pow x n)

def diff (x y : P) := add x (y.map J.neg)
def atJ (x : P) (i : ℕ) := x.getD i (J.num 0)

variable {R : Type*} [CommRing R] (p : Point R)
noncomputable def pol : P → R[X]
  | [] => 0
  | t::ts => C (t.eval p)+X*pol ts

lemma pol_add (x y : P) : pol p (add x y) = pol p x + pol p y := by
  induction x generalizing y with
  | nil => simp [pol,add]
  | cons t ts ih =>
    cases y with
    | nil => simp [pol,add]
    | cons u us => rw [add,pol,pol,pol,J.eval_plus,map_add,ih];ring

lemma pol_diff (x y : P) : pol p (diff x y) = pol p x - pol p y := by
  have hn : pol p (y.map J.neg) = -pol p y := by
    induction y with
    | nil => simp [pol]
    | cons a b ih => rw [List.map_cons,pol,pol,ih,J.eval_neg,map_neg];ring
  rw [diff,pol_add,hn,sub_eq_add_neg]

lemma pol_scalar (x : J) (y : P) : pol p (y.map x.prod) = C (x.eval p) * pol p y := by
  induction y with
  | nil => simp [pol]
  | cons a b ih => rw [List.map_cons,pol,pol,ih,J.eval_prod,map_mul];ring

lemma pol_mul (x y : P) : pol p (mul x y) = pol p x * pol p y := by
  induction x with
  | nil => simp [pol,mul]
  | cons a b ih =>
    rw [mul,pol_add,pol_scalar,pol,pol,J.eval_num,Int.cast_zero,map_zero,ih];ring

lemma pol_one (x : J) : pol p [x] = C (x.eval p) := by simp [pol]

lemma pol_pow (x : P) (n : ℕ) : pol p (pow x n) = (pol p x)^n := by
  induction n with
  | zero => simp [pow,pol_one,J.eval_num]
  | succ n ih => rw [pow,pol_mul,ih,pow_succ']

lemma pol_at (x : P) (i : ℕ) : (pol p x).coeff i = (atJ x i).eval p := by
  induction x generalizing i with
  | nil => simp [pol,atJ,List.getD,J.eval_num]
  | cons a b ih =>
    cases i with
    | zero => simp [pol,atJ,List.getD]
    | succ i => rw [pol,coeff_add,coeff_C,coeff_X_mul,ih];simp [atJ,List.getD]

lemma pol_bound {x : P} {n : ℕ} (hx : x.length ≤ n+1) :
    (pol p x).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [pol_at,atJ,List.getD,List.getElem?_eq_none (by omega)]
  simp [J.eval_num]

lemma pol_zero {x : P} (hz : x.all J.zero = true) : pol p x = 0 := by
  induction x with
  | nil => rfl
  | cons a b ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hz
    rw [pol,a.sound p hz.1,ih hz.2,map_zero,mul_zero,zero_add]

lemma pol_drop {x : P} {n : ℕ} (hz : (x.drop n).all J.zero = true) :
    ∀ i, n ≤ i → (pol p x).coeff i = 0 := by
  intro i hi
  have he := congrArg (fun f : R[X] => f.coeff (i-n)) (pol_zero p hz)
  rw [pol_at,coeff_zero,atJ,List.getD,List.getElem?_drop,Nat.add_sub_of_le hi] at he
  rw [pol_at,atJ,List.getD]
  exact he

end MF01.Extra7
