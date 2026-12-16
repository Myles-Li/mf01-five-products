import NLA.MF01.Contact

/-! Small kernel-checkable integer polynomial certificates.
    Coefficients are stored in ascending order and may have trailing zeros. -/

open Polynomial

namespace MF01.ZPoly

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs

def scale (a : ℤ) (l : List ℤ) : List ℤ := l.map (a * ·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)

def pow (x : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => mul x (pow x n)

def weight : ℤ → List ℤ → List ℤ
  | _, [] => []
  | n, a::as => (n*a)::weight (n+1) as

def diff : List ℤ → List ℤ
  | [] => []
  | _::as => weight 1 as

noncomputable def poly : List ℤ → ℝ[X]
  | [] => 0
  | a::as => C (a:ℝ) + X * poly as

lemma poly_add (a b : List ℤ) : poly (add a b) = poly a + poly b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons a t ih =>
    cases b with
    | nil => simp [add,poly]
    | cons b u => simp only [add,poly,ih,Int.cast_add,map_add]; ring

lemma poly_scale (a : ℤ) (b : List ℤ) : poly (scale a b) = C (a:ℝ) * poly b := by
  induction b with
  | nil => simp [scale,poly]
  | cons c t ih =>
    rw [show scale a (c::t) = a*c :: scale a t from rfl,poly,poly,ih,Int.cast_mul,map_mul]
    ring

lemma poly_mul (a b : List ℤ) : poly (mul a b) = poly a * poly b := by
  induction a with
  | nil => simp [mul,poly]
  | cons c t ih =>
    rw [mul,poly_add,poly_scale,poly,poly,ih,Int.cast_zero,map_zero]
    ring

lemma poly_pow (a : List ℤ) (n : ℕ) : poly (pow a n) = (poly a)^n := by
  induction n with
  | zero => simp [pow,poly]
  | succ n ih => rw [pow,poly_mul,ih,pow_succ']

lemma poly_weight (n : ℤ) (a : List ℤ) :
    poly (weight n a) = C (n:ℝ) * poly a + X * derivative (poly a) := by
  induction a generalizing n with
  | nil => simp [weight,poly]
  | cons c t ih =>
    rw [weight,poly,poly,ih,Int.cast_mul,Int.cast_add,Int.cast_one,map_mul,map_add,
      map_one,map_add,derivative_C,derivative_mul,derivative_X]
    ring

lemma poly_diff (a : List ℤ) : poly (diff a) = derivative (poly a) := by
  cases a with
  | nil => simp [diff,poly]
  | cons c t => simp [diff,poly,poly_weight,derivative_mul]

lemma poly_coeff (a : List ℤ) (n : ℕ) : (poly a).coeff n = (a.getD n 0 : ℝ) := by
  induction a generalizing n with
  | nil => simp [poly,List.getD]
  | cons c t ih =>
    cases n with
    | zero => simp [poly,List.getD]
    | succ n =>
      rw [poly,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

lemma poly_degree (a : List ℤ) {d : ℕ} (h : a.length ≤ d+1)
    (hn : a.getD d 0 ≠ 0) : (poly a).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hl
    rw [poly_coeff,List.getD,List.getElem?_eq_none (by omega)]
    simp
  · rw [poly_coeff]
    exact_mod_cast hn

/-- Kernel executable witness. d is the coefficient of degree 16 of A.
    The last equality fixes A²-R up to its constant term. -/
def valid (a b : ℕ) (A R : List ℤ) : Bool :=
  let d := A.getD 16 0
  d != 0 && R.length ≤ 16 && R.getD 15 0 != 0 &&
  diff (add (mul A A) (scale (-1) R)) ==
    scale (32*d*d) (mul (pow [1,1] (a-1)) (pow [-1,1] (b-1)))

end MF01.ZPoly
