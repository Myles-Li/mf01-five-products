import NLA.MF01.CrossLiftObstruct
import NLA.MF01.DigitPoly13

/-! Lift compact tables to polynomial equalities by evaluating the
    third variable at the indeterminate in the fraction field of F[X].
    No bound on, or infinitude of, the residue field is needed. -/
open Polynomial
namespace MF01.LastGate.CrossLift
open Digits13 Digits13.Form
abbrev Tables := List (List (List ℕ))
def stk (p : Tables) := stack (p.map table)
def cf (p : Tables) (i : ℕ) := (p.map table).getD i 0
noncomputable def poly {F : Type*} [Field F] (x y : F) (p : Tables) :=
  series x y 0 (p.map table)

variable {F K : Type*} [Field F] [Field K]
variable (x y : F)

lemma poly_coeff (p : Tables) (i : ℕ) : (poly x y p).coeff i=ev x y 0 (cf p i) :=
  entry_series _ _ _ _ _

lemma eval_row (f : F →+* K) (t : K) (a : List ℕ) :
    ev (f x) (f y) t (row a)=f (ev x y 0 (row a)) := by
  induction a with
  | nil => simp [row]
  | cons u us ih =>
    cases us with
    | nil => simp [row,ev]
    | cons v vs =>
      rw [row,ev_add,ev_mul,ev_X₁,ih,ev_add,ev_mul,ev_X₁,map_add,map_mul]
      simp [ev]

lemma eval_table (f : F →+* K) (t : K) (a : List (List ℕ)) :
    ev (f x) (f y) t (table a)=f (ev x y 0 (table a)) := by
  induction a with
  | nil => simp [table]
  | cons u us ih =>
    cases us with
    | nil => exact eval_row x y f t u
    | cons v vs =>
      rw [table,ev_add,ev_mul,ev_X₂,ih,eval_row,ev_add,ev_mul,ev_X₂,map_add,map_mul]

lemma eval_stk (f : F[X] →+* K) (a : Tables) :
    ev (f (C x)) (f (C y)) (f X) (stk a)=f (poly x y a) := by
  unfold stk poly
  induction a with
  | nil => simp [stack,series]
  | cons u us ih =>
    have ht := eval_table x y (f.comp C) (f X) u
    simp only [RingHom.comp_apply] at ht
    cases us with
    | nil => simpa [stack,series] using ht
    | cons v vs =>
      simp only [List.map_cons] at ih ⊢
      rw [stack,series,ev_add,ev_mul,ev_X₃,ih,ht,map_add,map_mul]

def wForm := X₂^5*X₃^2-6*X₂^4*X₃^4+22*X₂^3*X₃^6-55*X₂^2*X₃^8+
  99*X₂*X₃^10-132*X₃^12

lemma eval_w [CharP K 13] (f : F[X] →+* K) :
    ev (f (C x)) (f (C y)) (f X) wForm=f (wt y) := by
  simp [wForm,wt]
  rw [ev_num _ _ _ 22,ev_num _ _ _ 55,ev_num _ _ _ 99,ev_num _ _ _ 132]
  simp only [map_ofNat]

variable [CharP F 13]
lemma stk_pow {p q : Tables} {n k : ℕ} {b : Box} (ht : test b k (stk p^n-stk q)=true) :
    poly x y p^n=poly x y q := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  apply IsFractionRing.injective F[X] K
  have h := Form.same (f (C x)) (f (C y)) (f X) ht
  rw [ev_pow,eval_stk,eval_stk,← map_pow] at h
  exact h

lemma stk_mul_w {p q : Tables} {k : ℕ} {b : Box} (ht : test b k (wForm*stk p-stk q)=true) :
    wt y*poly x y p=poly x y q := by
  let K := FractionRing F[X]
  let f : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (f.comp C) 13 (by decide)
  apply IsFractionRing.injective F[X] K
  have h := Form.same (f (C x)) (f (C y)) (f X) ht
  rw [ev_mul,eval_w,eval_stk,eval_stk,← map_mul] at h
  exact h

end MF01.LastGate.CrossLift
