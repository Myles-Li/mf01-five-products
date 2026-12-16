import NLA.MF01.DigitForm13
open Polynomial
namespace MF01.Digits13.Form
variable {F : Type*} [Field F] (x y z : F)

/-- Low-order first. The coefficients in a row are in X₁. -/
def row : List ℕ → Form
  | [] => 0
  | [a] => mono a 0 0 0
  | a::b::l => mono a 0 0 0+X₁*row (b::l)

def table : List (List ℕ) → Form
  | [] => 0
  | [r] => row r
  | r::s::l => row r+X₂*table (s::l)

def stack : List Form → Form
  | [] => 0
  | [r] => r
  | r::s::l => r+X₃*stack (s::l)

noncomputable def series : List Form → F[X]
  | [] => 0
  | r::l => C (ev x y z r)+X*series l

lemma entry_series (l : List Form) (i : ℕ) :
    (series x y z l).coeff i=ev x y z (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp [series,List.getD]
  | cons r rs ih =>
    cases i with
    | zero => simp [series,List.getD]
    | succ i =>
      rw [series,coeff_add,coeff_C,coeff_X_mul,ih]
      simp [List.getD]

def addFirst (f : ℕ → Form) : ℕ → Form
  | 0 => 0
  | n+1 => addFirst f n+f n

lemma eval_first (f : ℕ → Form) (n : ℕ) :
    ev x y z (addFirst f n)=∑ i ∈ Finset.range n,ev x y z (f i) := by
  induction n with
  | zero => simp [addFirst]
  | succ n ih => rw [addFirst,ev_add,ih,Finset.sum_range_succ]

def atPow (l : List Form) : ℕ → ℕ → Form
  | 0,k => if k=0 then 1 else 0
  | n+1,k => addFirst (fun i => l.getD i 0*atPow l n (k-i)) (min l.length (k+1))

lemma eval_atPow (l : List Form) (n k : ℕ) :
    ev x y z (atPow l n k)=(series x y z l^n).coeff k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k=0 <;> simp [atPow,h,coeff_one]
  | succ n ih =>
    rw [atPow,eval_first,pow_succ',coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (series x y z l).coeff i*(series x y z l^n).coeff j)]
    simp only [ev_mul,ih,entry_series]
    refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) ?_
    intro i hi hj
    rw [Finset.mem_range] at hi hj
    rw [List.getD,List.getElem?_eq_none (by omega)]
    simp

end MF01.Digits13.Form
