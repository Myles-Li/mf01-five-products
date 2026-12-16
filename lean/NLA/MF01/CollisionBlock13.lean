import NLA.MF01.CollisionGrade13

/-! Read the homogeneous multipliers without elaborating an expression
for each of their monomials. Only existence of a scalar is needed:
it will multiply a known zero equation. -/
namespace MF01.Seven.Big
open Digits13.Weighted Ix

structure Block where
  mass : ℕ
  code : ℕ

def Block.none : Block := ⟨0,0⟩
def Block.join (k i : ℕ) (a b : Block) : Block :=
  ⟨a.mass+b.mass,a.code+(b.code <<< (k*i))⟩

def Block.cell (w : ℕ) (a : Block) : Cell := ⟨w,a.mass,a.code,true⟩

variable {F : Type*} [Field F] {x : Ix → F} {k w i l : ℕ} {a b : Block}

def Valid (x : Ix → F) (k w : ℕ) (a : Block) :=
  ∃ y, Terms (grade x) (2^k) w a.mass a.code y

lemma vacant : Valid x k w Block.none := ⟨0,Terms.empty⟩

lemma Valid.good (h : Valid x k w a) : ∃ y, Good (grade x) (2^k) (a.cell w) y := by
  obtain ⟨y,h⟩ := h
  exact ⟨y,fun _ => h⟩

lemma Valid.join {y : F} (ha : Valid x k w a) (hb : Valid x k (w-l) b)
    (hl : l≤w) (hy : (grade x).mon l i y) : Valid x k w (Block.join k i a b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hm := (Terms.term (G:=grade x) (B:=2^k) 1 i hy).mul hv
  rw [Nat.add_sub_of_le hl,one_mul,one_mul,Nat.cast_one,one_mul,mul_comm _ b.code] at hm
  refine ⟨u+y*v,?_⟩
  simpa only [Block.join,Nat.shiftLeft_eq,pow_mul] using hu.add hm

def start (k w t : ℕ) : Block :=
  if w=1 then Block.none else ⟨t%16,(t%16) <<< (k*(w%2))⟩

lemma start_ok (t : ℕ) : Valid x k w (start k w t) := by
  unfold start
  split
  · exact vacant
  rename_i h
  have hm : (grade x).mon w (w%2) (x x2^((w-3*(w%2))/2)*x x3^(w%2)) :=
    ⟨(w-3*(w%2))/2,w%2,0,0,0,0,by omega,by simp,by simp⟩
  refine ⟨((t%16:ℕ):F)*(x x2^((w-3*(w%2))/2)*x x3^(w%2)),?_⟩
  simpa only [Nat.shiftLeft_eq,pow_mul] using
    (Terms.term (G:=grade x) (B:=2^k) (t%16) _ hm)

/-- Increasing c by two consumes six units of weight.
The available c exponents all have the parity of w. -/
def line (k : ℕ) : ℕ → ℕ → ℕ → Block
  | 0,_,_ => Block.none
  | n+1,w,t =>
      if 6≤w then Block.join k 2 (start k w t) (line k n (w-6) (t/16))
      else start k w t

lemma line_ok (n t : ℕ) : Valid x k w (line k n w t) := by
  induction n generalizing w t with
  | zero => exact vacant
  | succ n ih =>
    rw [line]
    split
    · rename_i h
      exact (start_ok t).join (ih _) h ((grade x).times (vars x x3) (vars x x3))
    exact start_ok _

/-- A 20-nibble lane is enough for all weights used here. Even if the
input has excess digits, the recursion reads only valid monomials. -/
def sheet (k : ℕ) : ℕ → ℕ → ℕ → Block
  | 0,_,_ => Block.none
  | n+1,w,t =>
      let top := line k (w/6+1) w (t%2^80)
      if 4≤w then Block.join k 39 top (sheet k n (w-4) (t/2^80))
      else top

lemma sheet_ok (n t : ℕ) : Valid x k w (sheet k n w t) := by
  induction n generalizing w t with
  | zero => exact vacant
  | succ n ih =>
    rw [sheet]
    split
    · rename_i h
      exact (line_ok _ _).join (ih _) h (vars x x4)
    exact line_ok _ _

def extend {α : Type} (k l i : ℕ) (low : ℕ → α → Block) :
    ℕ → List α → Block
  | _,[] => Block.none
  | w,h::t =>
    if l≤w then Block.join k i (low w h) (extend k l i low (w-l) t)
    else low w h

lemma extend_ok {α : Type} {low : ℕ → α → Block}
    (h : ∀ w u,Valid x k w (low w u)) {y : F} (hy : (grade x).mon l i y)
    (data : List α) : Valid x k w (extend k l i low w data) := by
  induction data generalizing w with
  | nil => exact vacant
  | cons u us ih =>
    rw [extend]
    split
    · rename_i hl
      exact (h _ _).join ih hl hy
    exact h _ _

abbrev Table := List (List (List ℕ))
def decode (k : ℕ) : ℕ → Table → Block :=
  extend k 7 63897 (extend k 6 47323 (extend k 5 778
    (fun w t => sheet k (w/4+1) w t)))

theorem decode_good (x : Ix → F) (k w : ℕ) (t : Table) :
    ∃ y, Good (grade x) (2^k) ((decode k w t).cell w) y := by
  apply Valid.good
  exact extend_ok (fun _ _ => extend_ok (fun _ _ =>
    extend_ok (fun _ _ => sheet_ok _ _) (vars x x5) _) (vars x x6) _) (vars x x7) t

end MF01.Seven.Big
