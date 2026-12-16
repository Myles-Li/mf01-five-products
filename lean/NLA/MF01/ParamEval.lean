import NLA.MF01.Packed

/-! Use one signed-radix identity for all coefficients of a polynomial
in the parameter. The check is valid in every field without reducing
the coefficient field to its prime subfield. -/
open Polynomial
namespace MF01.ParamCheck
variable {F : Type*} [Field F]

noncomputable def val (x : F) : List ℤ → F
  | [] => 0
  | a::as => (a:F)+x*val x as

lemma val_add (x : F) (a b : List ℤ) :
    val x (ZPoly.add a b)=val x a+val x b := by
  induction a generalizing b with
  | nil => simp [ZPoly.add,val]
  | cons a ax ih =>
    cases b with
    | nil => simp [ZPoly.add,val]
    | cons b bx => simp only [ZPoly.add,val,ih,Int.cast_add];ring

lemma val_scale (x : F) (a : ℤ) (b : List ℤ) :
    val x (ZPoly.scale a b)=a*val x b := by
  induction b with
  | nil => simp [ZPoly.scale,val]
  | cons b bs ih =>
    rw [show ZPoly.scale a (b::bs)=a*b :: ZPoly.scale a bs from rfl,val,ih,val,Int.cast_mul]
    ring

lemma val_mul (x : F) (a b : List ℤ) :
    val x (ZPoly.mul a b)=val x a*val x b := by
  induction a with
  | nil => simp [ZPoly.mul,val]
  | cons a ax ih =>
    rw [ZPoly.mul,val_add,val_scale,val,val,ih,Int.cast_zero]
    ring

lemma val_zero (x : F) {a : List ℤ} (h : ZPoly.zero a=true) : val x a=0 := by
  induction a with
  | nil => rfl
  | cons a ax ih =>
    simp only [ZPoly.zero,Bool.and_eq_true,beq_iff_eq] at h
    rw [val,h.1,ih h.2,Int.cast_zero,mul_zero,add_zero]

noncomputable def expand (x : F) : BiPoly.T → F[X]
  | [] => 0
  | a::as => C (val x a)+X*expand x as

lemma expand_add (x : F) (a b : BiPoly.T) :
    expand x (BiPoly.add a b)=expand x a+expand x b := by
  induction a generalizing b with
  | nil => simp [expand,BiPoly.add]
  | cons a ax ih =>
    cases b with
    | nil => simp [expand,BiPoly.add]
    | cons b bx =>
      rw [BiPoly.add,expand,expand,expand,ih,val_add,map_add]
      ring

lemma expand_scale (x : F) (a : List ℤ) (b : BiPoly.T) :
    expand x (b.map (ZPoly.mul a))=C (val x a)*expand x b := by
  induction b with
  | nil => simp [expand]
  | cons b bx ih =>
    rw [List.map_cons,expand,expand,ih,val_mul,map_mul]
    ring

lemma expand_mul (x : F) (a b : BiPoly.T) :
    expand x (BiPoly.mul a b)=expand x a*expand x b := by
  induction a with
  | nil => simp [expand,BiPoly.mul]
  | cons a ax ih =>
    rw [BiPoly.mul,expand_add,expand_scale,expand,expand,ih,val,map_zero]
    ring

lemma expand_coeff (x : F) (a : BiPoly.T) (n : ℕ) :
    (expand x a).coeff n=val x (a.getD n []) := by
  induction a generalizing n with
  | nil => simp [expand,List.getD,val]
  | cons a ax ih =>
    cases n with
    | zero => simp [expand,List.getD]
    | succ n =>
      rw [expand,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

def power (a : BiPoly.T) : ℕ → BiPoly.T
  | 0 => [[1]]
  | n+1 => BiPoly.mul a (power a n)

lemma power_val (x : F) (a : BiPoly.T) (n : ℕ) :
    expand x (power a n)=(expand x a)^n := by
  induction n with
  | zero => simp [expand,power,val]
  | succ n ih => rw [power,expand_mul,ih,pow_succ']

lemma size_power (a : BiPoly.T) (n : ℕ) :
    BiPoly.size (power a n)≤(BiPoly.size a)^n := by
  induction n with
  | zero => rw [pow_zero,power];decide
  | succ n ih =>
    rw [power,pow_succ']
    exact (BiPoly.size_mul _ _).trans (Nat.mul_le_mul_left _ ih)

lemma size_at (a : BiPoly.T) (n : ℕ) :
    ZPoly.size (a.getD n [])≤BiPoly.size a := by
  induction a generalizing n with
  | nil => simp [List.getD,ZPoly.size,BiPoly.size]
  | cons a ax ih =>
    cases n with
    | zero => simp [List.getD,BiPoly.size]
    | succ n =>
      have hh := ih n
      simp only [BiPoly.size]
      exact hh.trans (Nat.le_add_left _ _)

lemma power_pack (B : ℤ) (a : BiPoly.T) (n : ℕ) :
    BiPoly.pack B (power a n)=ZPoly.pow (BiPoly.pack B a) n := by
  induction n with
  | zero => simp [power,ZPoly.pow,BiPoly.pack,ZPoly.atInt]
  | succ n ih => rw [power,BiPoly.pack_mul,ih,ZPoly.pow]

lemma pack_at (B : ℤ) (a : BiPoly.T) (n : ℕ) :
    ZPoly.atInt B (a.getD n [])=(BiPoly.pack B a).getD n 0 := by
  induction a generalizing n with
  | nil => simp [BiPoly.pack,List.getD,ZPoly.atInt]
  | cons a ax ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

end MF01.ParamCheck
