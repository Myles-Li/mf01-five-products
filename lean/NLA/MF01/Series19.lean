import NLA.MF01.Terms19
import NLA.MF01.RootFree19

/-! Identities for the leading coefficients (reverse ordering). -/

open Polynomial
namespace MF01.Terms19

abbrev Series := List Form

def neg (f : Form) := mul (one (-1)) f

def eqn (f g : Form) := zero (f ++ neg g)

def conv (f g : Series) (n : ℕ) : ℕ → Form
  | 0 => []
  | i+1 => mul (f.getD i []) (g.getD (n-i) []) ++ conv f g n i

def prodRow (f g : Series) (n : ℕ) := conv f g n (n+1)

def prodTest (f g h : Series) : Bool :=
  (List.range 20).all fun i => eqn (prodRow f g i) (h.getD i [])

variable {K : Type*} [Field K] (x : Point K)

lemma eval_neg (a : Form) : eval x (neg a) = -eval x a := by
  rw [neg,eval_mul,eval_one,Int.cast_neg,Int.cast_one,neg_one_mul]

lemma eval_conv (f g : Series) (n k : ℕ) :
    eval x (conv f g n k) =
      ∑ j ∈ Finset.range k, eval x (f.getD j []) * eval x (g.getD (n-j) []) := by
  induction k with
  | zero => simp [conv,eval]
  | succ k ih =>
    rw [conv,eval_append,eval_mul,ih,Finset.sum_range_succ,add_comm]

def Models (f : Series) (p : K[X]) (limit : ℕ) : Prop :=
  ∀ i, i < limit → eval x (f.getD i []) = p.coeff i

lemma eval_prodRow {f g : Series} {p q : K[X]} {n limit : ℕ} (hn : n < limit)
    (hf : Models x f p limit) (hg : Models x g q limit) :
    eval x (prodRow f g n) = (p*q).coeff n := by
  rw [prodRow,eval_conv,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j) n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hf _ (by omega),hg _ (by omega)]

variable [CharP K 19]

lemma eval_eqn {a b : Form} (h : eqn a b = true) : eval x a = eval x b := by
  have he := zero_sound x h
  rw [eval_append,eval_neg,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

lemma prodTest_sound {f g s : Series} {p q : K[X]} (h : prodTest f g s = true)
    (hf : Models x f p 20) (hg : Models x g q 20) : Models x s (p*q) 20 := by
  simp only [prodTest,List.all_eq_true,List.mem_range] at h
  intro n hn
  rw [← eval_eqn x (h n hn),eval_prodRow x hn hf hg]

end MF01.Terms19

namespace MF01.Hermite19

variable {K : Type*} [Field K]

lemma front_coeff {p : K[X]} (h : p.natDegree ≤ 32) (k i : ℕ) (hi : i ≤ 32*k) :
    ((reflect 32 p)^k).coeff i = (p^k).coeff (32*k-i) := by
  have hp : (reflect 32 p)^k = reflect (32*k) (p^k) := by
    clear hi
    induction k with
    | zero => simp [reflect_one]
    | succ k ih =>
      rw [pow_succ,ih,Nat.mul_succ,pow_succ,reflect_mul _ _ _ h]
      rw [natDegree_pow,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ h
  rw [hp,coeff_reflect,revAt_le hi]

end MF01.Hermite19
