import NLA.MF01.DigitWeight13
open Polynomial
namespace MF01.Digits13.Weighted

inductive Expr (α : Type)
  | scalar (a : ℕ)
  | var (i : α)
  | add (f g : Expr α)
  | mul (f g : Expr α)

namespace Expr
variable {α : Type}

instance (n : ℕ) : OfNat (Expr α) n := ⟨scalar n⟩
instance : Add (Expr α) := ⟨add⟩
instance : Mul (Expr α) := ⟨mul⟩
instance : Neg (Expr α) := ⟨fun f => 12*f⟩
instance : Sub (Expr α) := ⟨fun f g => f + -g⟩
def power (f : Expr α) : ℕ → Expr α
  | 0 => 1
  | n+1 => f*power f n
instance : Pow (Expr α) ℕ := ⟨power⟩

def run (k : ℕ) (p : α → ℕ × ℕ) : Expr α → Cell
  | scalar a => ⟨0,a,a,true⟩
  | var i => ⟨(p i).1,1,(2^k)^(p i).2,true⟩
  | add f g => plus (run k p f) (run k p g)
  | mul f g => times (run k p f) (run k p g)

variable {F : Type*} [Field F] (x : α → F)

def ev : Expr α → F
  | scalar a => a
  | var i => x i
  | add f g => ev f+ev g
  | mul f g => ev f*ev g

theorem good (G : Grading F) (k : ℕ) (p : α → ℕ × ℕ)
    (hp : ∀ i,G.mon (p i).1 (p i).2 (x i)) (f : Expr α) :
    Good G (2^k) (run k p f) (ev x f) := by
  induction f with
  | scalar a =>
    intro _
    simpa only [run,ev,pow_zero,mul_one] using (Terms.term (B:=2^k) (G:=G) a 0 G.one)
  | var i =>
    intro _
    simpa only [run,ev,Nat.cast_one,one_mul] using
      (Terms.term (B:=2^k) (G:=G) 1 (p i).2 (hp i))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

@[simp] lemma ev_zero : ev x 0=0 := Nat.cast_zero
@[simp] lemma ev_one : ev x 1=1 := Nat.cast_one
@[simp] lemma ev_two : ev x 2=2 := Nat.cast_ofNat (n:=2)
@[simp] lemma ev_var (i : α) : ev x (var i)=x i := rfl
@[simp] lemma ev_add (f g : Expr α) : ev x (f+g)=ev x f+ev x g := rfl
@[simp] lemma ev_mul (f g : Expr α) : ev x (f*g)=ev x f*ev x g := rfl
@[simp] lemma ev_pow (f : Expr α) (n : ℕ) : ev x (f^n)=ev x f^n := by
  change ev x (power f n)=_
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,ev_mul,ih,pow_succ']

@[simp] lemma ev_neg [CharP F 13] (f : Expr α) : ev x (-f)= -ev x f := by
  change ((12:ℕ):F)*ev x f=_
  rw [Nat.cast_ofNat]
  linear_combination ev x f * (LastGate.zero13 (F:=F))

@[simp] lemma ev_sub [CharP F 13] (f g : Expr α) : ev x (f-g)=ev x f-ev x g := by
  rw [show f-g=f+ -g from rfl,ev_add,ev_neg,sub_eq_add_neg]

noncomputable def series : List (Expr α) → F[X]
  | [] => 0
  | r::l => C (ev x r)+X*series l

lemma entry_series (l : List (Expr α)) (i : ℕ) :
    (series x l).coeff i=ev x (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp [series,List.getD]
  | cons r rs ih =>
    cases i with
    | zero => simp [series,List.getD]
    | succ i =>
      rw [series,coeff_add,coeff_C,coeff_X_mul,ih]
      simp [List.getD]

def addFirst (f : ℕ → Expr α) : ℕ → Expr α
  | 0 => 0
  | n+1 => addFirst f n+f n

lemma eval_first (f : ℕ → Expr α) (n : ℕ) :
    ev x (addFirst f n)=∑ i ∈ Finset.range n,ev x (f i) := by
  induction n with
  | zero => simp [addFirst]
  | succ n ih => rw [addFirst,ev_add,ih,Finset.sum_range_succ]

def atPow (l : List (Expr α)) : ℕ → ℕ → Expr α
  | 0,k => if k=0 then 1 else 0
  | n+1,k => addFirst (fun i => l.getD i 0*atPow l n (k-i)) (min l.length (k+1))

lemma eval_atPow (l : List (Expr α)) (n k : ℕ) :
    ev x (atPow l n k)=(series x l^n).coeff k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k=0 <;> simp [atPow,h,coeff_one]
  | succ n ih =>
    rw [atPow,eval_first,pow_succ',coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (series x l).coeff i*(series x l^n).coeff j)]
    simp only [ev_mul,ih,entry_series]
    refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) ?_
    intro i hi hj
    rw [Finset.mem_range] at hi hj
    rw [List.getD,List.getElem?_eq_none (by omega)]
    simp

end Expr
end MF01.Digits13.Weighted
