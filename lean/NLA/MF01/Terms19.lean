import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Sparse certificates in five parameters. Sorting is used only to find
    cancellations: every cancellation checks all exponents explicitly. -/

namespace MF01.Terms19

structure Mon where
  y : ℕ
  z : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Mon.add (s t : Mon) : Mon :=
  ⟨s.y+t.y,s.z+t.z,s.w+t.w,s.a+t.a,s.b+t.b⟩

def Mon.key (s : Mon) : ℕ := s.y + 32*(s.z + 32*(s.w + 32*(s.a + 32*s.b)))

abbrev Term := Mon × ℤ
abbrev Form := List Term

def unit : Mon := ⟨0,0,0,0,0⟩

def one (v : ℤ) : Form := [(unit,v)]

def product (s t : Term) : Term := (s.1.add t.1,s.2*t.2)

def mul (f g : Form) : Form := f.flatMap fun s => g.map (product s)

def check : Term → Form → Bool
  | s, [] => s.2 % 19 == 0
  | s, t::ts =>
    if s.1 = t.1 then check (t.1,s.2+t.2) ts
    else (s.2 % 19 == 0) && check t ts

def merge : ℕ → Form → Form → Form
  | 0, l, r => l++r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, s::ss, t::ts =>
    if s.1.key ≤ t.1.key then s :: merge n ss (t::ts)
    else t :: merge n (s::ss) ts

def sort : ℕ → Form → Form
  | 0, f => f
  | n+1, f =>
    let m := f.length/2
    if m = 0 then f
    else merge f.length (sort n (f.take m)) (sort n (f.drop m))

def zero (f : Form) : Bool := check (unit,0) (sort 16 f)

structure Point (K : Type*) where
  y : K
  z : K
  w : K
  a : K
  b : K

variable {K : Type*} [Field K] (x : Point K)

def mon (m : Mon) : K := x.y^m.y * x.z^m.z * x.w^m.w * x.a^m.a * x.b^m.b

def atom (s : Term) : K := mon x s.1 * s.2

def eval (f : Form) : K := (f.map (atom x)).sum

lemma eval_append (f g : Form) : eval x (f ++ g) = eval x f + eval x g := by
  simp [eval]

lemma eval_cons (s : Term) (f : Form) : eval x (s::f) = atom x s + eval x f := by
  simp [eval]

lemma eval_one (v : ℤ) : eval x (one v) = (v:K) := by
  simp [eval,atom,mon,unit,one]

lemma atom_product (s t : Term) : atom x (product s t) = atom x s * atom x t := by
  simp only [atom,mon,product,Mon.add,pow_add,Int.cast_mul]
  ring

lemma eval_map (s : Term) (g : Form) :
    eval x (g.map (product s)) = atom x s * eval x g := by
  induction g with
  | nil => simp [eval]
  | cons t ts ih => rw [List.map_cons,eval_cons,atom_product,ih,eval_cons,mul_add]

lemma eval_mul (f g : Form) : eval x (mul f g) = eval x f * eval x g := by
  induction f with
  | nil => simp [eval,mul]
  | cons s ss ih =>
    rw [show mul (s::ss) g = g.map (product s) ++ mul ss g from rfl,
      eval_append,eval_map,ih,eval_cons,add_mul]

lemma eval_merge (n : ℕ) (f g : Form) :
    eval x (merge n f g) = eval x f + eval x g := by
  induction n generalizing f g with
  | zero => exact eval_append _ _ _
  | succ n ih =>
    cases f with
    | nil => simp [merge,eval]
    | cons s ss =>
      cases g with
      | nil => simp [merge,eval]
      | cons t ts =>
        rw [merge]
        split <;> rw [eval_cons,ih,eval_cons,eval_cons] <;> ring

lemma eval_sort (n : ℕ) (f : Form) : eval x (sort n f) = eval x f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sort]
    split
    · rfl
    · rw [eval_merge,ih,ih,← eval_append,List.take_append_drop]

variable [CharP K 19]

lemma vanish {s : Term} (hs : s.2 % 19 = 0) : atom x s = 0 := by
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hs
  have hn : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  rw [atom,ha,Int.cast_mul,Int.cast_ofNat,hn,zero_mul,mul_zero]

lemma check_sound {s : Term} {f : Form} (h : check s f = true) :
    atom x s + eval x f = 0 := by
  induction f generalizing s with
  | nil =>
    simp only [check,beq_iff_eq] at h
    simp [eval,vanish x h]
  | cons t ts ih =>
    rw [check] at h
    rw [eval_cons]
    split at h
    · rename_i he
      have hv := ih h
      rw [← add_assoc,← show atom x (t.1,s.2+t.2) = atom x s + atom x t by
        simp only [atom,he,Int.cast_add,mul_add]]
      exact hv
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [vanish x h.1,zero_add]
      exact ih h.2

lemma zero_sound {f : Form} (h : zero f = true) : eval x f = 0 := by
  have hh := check_sound x h
  rw [eval_sort] at hh
  simpa [atom] using hh

end MF01.Terms19
