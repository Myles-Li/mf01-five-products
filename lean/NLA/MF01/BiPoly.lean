import NLA.MF01.IntPoly

/-! Bivariate polynomial arithmetic with an explicit evaluation map at an
    arbitrary real parameter. No syntactic cancellation assumptions. -/

open Polynomial

namespace MF01

namespace ZPoly

def zero : List ℤ → Bool
  | [] => true
  | x::xs => x == 0 && zero xs

def atInt (a : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x + a * atInt a xs

def delta (p : List ℤ) : ℤ := atInt 1 p - atInt (-1) p

lemma poly_zero {l : List ℤ} (h : zero l = true) : poly l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [zero, Bool.and_eq_true, beq_iff_eq] at h
    simp [poly,h.1,ih h.2]

lemma poly_atInt (a : ℤ) (p : List ℤ) : (atInt a p : ℝ) = (poly p).eval (a:ℝ) := by
  induction p with
  | nil => simp [atInt,poly]
  | cons x xs ih => simp [atInt,poly,ih]

lemma poly_delta (p : List ℤ) :
    (delta p : ℝ) = (poly p).eval 1 - (poly p).eval (-1) := by
  simp [delta,poly_atInt]

end ZPoly

namespace BiPoly

abbrev T := List (List ℤ)

def add : T → T → T
  | [], b => b
  | a, [] => a
  | a::as, b::bs => ZPoly.add a b :: add as bs

def mul : T → T → T
  | [], _ => []
  | a::as, b => add (b.map (ZPoly.mul a)) ([] :: mul as b)

def zero : T → Bool
  | [] => true
  | x::xs => ZPoly.zero x && zero xs

def pair (a b : List ℤ) : T := List.zipWith (fun x y => [x,y]) a b

noncomputable def poly (t : ℝ) : T → ℝ[X]
  | [] => 0
  | a::as => C ((ZPoly.poly a).eval t) + X * poly t as

variable (t : ℝ)

lemma poly_add (a b : T) : poly t (add a b) = poly t a + poly t b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons a ax ih =>
    cases b with
    | nil => simp [add,poly]
    | cons b bx =>
      simp only [add,poly,ih,ZPoly.poly_add,eval_add,map_add]
      ring

lemma poly_scale (a : List ℤ) (b : T) :
    poly t (b.map (ZPoly.mul a)) = C ((ZPoly.poly a).eval t) * poly t b := by
  induction b with
  | nil => simp [poly]
  | cons c xs ih =>
    simp only [List.map_cons,poly,ih,ZPoly.poly_mul,eval_mul,map_mul]
    ring

lemma poly_mul (a b : T) : poly t (mul a b) = poly t a * poly t b := by
  induction a with
  | nil => simp [mul,poly]
  | cons a ax ih =>
    rw [mul,poly_add,poly_scale,poly,poly,ih]
    simp only [ZPoly.poly,eval_zero,map_zero]
    ring

lemma poly_pair (a b : List ℤ) (h : a.length = b.length) :
    poly t (pair a b) = ZPoly.poly a + C t * ZPoly.poly b := by
  induction a generalizing b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp h.symm
    simp [this,pair,poly,ZPoly.poly]
  | cons a ax ih =>
    cases b with
    | nil => simp at h
    | cons b bx =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [show pair (a::ax) (b::bx) = [a,b]::pair ax bx from rfl,poly,ih _ h]
      simp [ZPoly.poly]
      ring

lemma poly_coeff (a : T) (n : ℕ) :
    (poly t a).coeff n = (ZPoly.poly (a.getD n [])).eval t := by
  induction a generalizing n with
  | nil => simp [poly,List.getD,ZPoly.poly]
  | cons c xs ih =>
    cases n with
    | zero => simp [poly,List.getD]
    | succ n =>
      rw [poly,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

lemma poly_zero {a : T} (h : zero a = true) : poly t a = 0 := by
  induction a with
  | nil => rfl
  | cons c xs ih =>
    simp only [zero, Bool.and_eq_true] at h
    simp [poly,ZPoly.poly_zero h.1,ih h.2]

lemma coeff_drop (a : T) (d n : ℕ) :
    (poly t a).coeff (d+n) = (poly t (a.drop d)).coeff n := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    cases a with
    | nil => simp [poly]
    | cons x xs =>
      rw [Nat.succ_add, poly,coeff_add,coeff_C,coeff_X_mul,ih]
      simp

lemma degree_drop {a : T} (h : zero (a.drop 16) = true) : (poly t a).natDegree ≤ 15 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 16 ≤ n by omega)
  rw [coeff_drop,poly_zero t h,coeff_zero]

def residual (A : T) (H G : List ℤ) : T := add (mul A A) (pair H G)

def checkBezout (W : T) (H G U V : List ℤ) (k : ℤ) : Bool :=
  ZPoly.zero (ZPoly.add
    (ZPoly.add (ZPoly.mul U (W.getD 15 [])) (ZPoly.mul V (W.getD 14 [])))
    (ZPoly.scale (-k) [ZPoly.delta H, ZPoly.delta G]))

def valid (a b : ℕ) (A : T) (H G U V : List ℤ) (d k : ℤ) : Bool :=
  let F := ZPoly.mul (ZPoly.pow [1,1] (a-1)) (ZPoly.pow [-1,1] (b-1))
  let W := residual A H G
  d != 0 && k != 0 && A.getD 16 [] == [d] && H.length == G.length &&
  ZPoly.diff H == ZPoly.scale (-32*d*d) (0::F) &&
  ZPoly.diff G == ZPoly.scale (-32*d*d) (F ++ [0]) &&
  zero (W.drop 16) && checkBezout W H G U V k

lemma checkBezout_sound {W : T} {H G U V : List ℤ} {k : ℤ}
    (ok : checkBezout W H G U V k = true) (hk : (k:ℝ) ≠ 0)
    (hw : (poly t W).natDegree ≤ 12) :
    (ZPoly.delta H : ℝ) + t * (ZPoly.delta G : ℝ) = 0 := by
  have h15 := coeff_eq_zero_of_natDegree_lt (show (poly t W).natDegree < 15 by omega)
  have h14 := coeff_eq_zero_of_natDegree_lt (show (poly t W).natDegree < 14 by omega)
  rw [poly_coeff] at h15 h14
  have he := congrArg (Polynomial.eval t) (ZPoly.poly_zero ok)
  rw [ZPoly.poly_add,ZPoly.poly_add,ZPoly.poly_mul,ZPoly.poly_mul,ZPoly.poly_scale,
    eval_add,eval_add,eval_mul,eval_mul,eval_mul,h15,h14] at he
  simpa [ZPoly.poly,hk] using he

end BiPoly
end MF01
