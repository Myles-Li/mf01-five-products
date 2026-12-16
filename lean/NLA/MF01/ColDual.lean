import NLA.MF01.ColCode
import NLA.MF01.Series19
import Mathlib.Tactic.LinearCombination

/-! Linear coefficients in the weight-13 variable. Up to total weight 25,
no product contains its square. The first five variables use weights 1..5. -/

namespace MF01.Terms19.ColPack
open Expr Polynomial

structure Duo (n : ℕ) where
  fst : Expr n
  snd : Expr (n-13)

namespace Duo

variable {n m : ℕ} {F : Type*} [Field F] (x : Point F) (b : F)

def empty (n : ℕ) : Duo n := ⟨data n [],data _ []⟩

def single (f : Expr n) : Duo n := ⟨f,data _ []⟩

def add (f g : Duo n) : Duo n := ⟨plus f.fst g.fst,plus f.snd g.snd⟩

def mul (f : Duo n) (g : Duo m) : Duo (n+m) :=
  ⟨prod f.fst g.fst, plus
    (if h : 13 ≤ n then (show n-13+m=n+m-13 by omega) ▸ prod f.snd g.fst else data _ [])
    (if h : 13 ≤ m then (show n+(m-13)=n+m-13 by omega) ▸ prod f.fst g.snd else data _ [])⟩

def scale (k : ℕ) (f : Duo n) : Duo n :=
  ⟨prod f.fst (data 0 [(unit,k)]),prod f.snd (data 0 [(unit,k)])⟩

def minus (f g : Duo n) := add f (scale 18 g)

def value (f : Duo n) := applyAt x f.fst + b*(if 13 ≤ n then applyAt x f.snd else 0)

def certify (v w z : Duo n) :=
  cert v.fst w.fst z.fst && cert v.snd w.snd z.snd

lemma recast {i j : ℕ} (h : i=j) (f : Expr i) :
    applyAt x (h ▸ f : Expr j) = applyAt x f := by subst j;rfl

lemma value_cast {i j : ℕ} (h : i=j) (f : Duo i) :
    value x b (h ▸ f : Duo j) = value x b f := by subst j;rfl

lemma value_empty (i : ℕ) : value x b (empty i)=0 := by simp [empty,value,applyAt,read]

lemma value_single (f : Expr n) : value x b (single f) = applyAt x f := by
  simp [single,value,applyAt,read]

lemma value_add (f g : Duo n) : value x b (add f g) = value x b f + value x b g := by
  simp only [value,add,applyAt]
  split <;> ring

lemma value_mul (f : Duo n) (g : Duo m) (h : n+m < 26) :
    value x b (mul f g) = value x b f * value x b g := by
  simp only [value,mul,applyAt]
  by_cases hn : 13 ≤ n
  · have hm : ¬13 ≤ m := by omega
    simp only [if_pos hn,if_neg hm,if_pos (show 13≤n+m by omega),dif_pos hn,dif_neg hm,
      recast,applyAt,read]
    ring
  by_cases hm : 13 ≤ m
  · simp only [if_neg hn,if_pos hm,if_pos (show 13≤n+m by omega),dif_neg hn,dif_pos hm,
      recast,applyAt,read]
    ring
  simp only [if_neg hn,if_neg hm,dif_neg hn,dif_neg hm,applyAt,read]
  split <;> ring

lemma value_scale (k : ℕ) (f : Duo n) :
    value x b (scale k f) = k * value x b f := by
  simp only [value,scale,applyAt]
  have he : read x [(unit,k)] = (k:F) := const_value x k
  rw [he];split <;> ring

lemma value_minus [CharP F 19] (f g : Duo n) :
    value x b (minus f g) = value x b f - value x b g := by
  rw [minus,value_add,value_scale,Nat.cast_ofNat]
  have hv : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  linear_combination (value x b g)*hv

lemma cert_ok [CharP F 19] {v w z : Duo n} (h : certify v w z = true) :
    value x b w = value x b v := by
  have he := Bool.and_eq_true_iff.mp h
  simp only [value,cert_sound x he.1,cert_sound x he.2]

abbrev Chunk := List (List Block)
abbrev Stream := List (Chunk × Chunk)

def load (base : ℕ) (s : Stream) (n : ℕ) : Duo n :=
  let f := s.getD n ([],[])
  ⟨layers base n f.1, layers base (n-13) f.2⟩

def get (s : Stream) (n : ℕ) : Duo n := load 32 s n

def row (f g : Stream) (n : ℕ) : ℕ → Duo n
  | 0 => empty n
  | i+1 => if h : i ≤ n then
    add ((Nat.add_sub_of_le h) ▸ mul (get f i) (get g (n-i))) (row f g n i)
    else empty n

def part (f g : Stream) (n : ℕ) := row f g n (n+1)

lemma row_eval (f g : Stream) (n i : ℕ) (hn : n < 26) (hi : i ≤ n+1) :
    value x b (row f g n i) =
    ∑ j ∈ Finset.range i, value x b (get f j)*value x b (get g (n-j)) := by
  induction i with
  | zero => simp [row,value_empty]
  | succ i ih =>
    rw [row,dif_pos (by omega),value_add,value_cast,value_mul _ _ _ _ (by omega),
      ih (by omega),Finset.sum_range_succ,add_comm]

def models (s : Stream) (p : F[X]) :=
  ∀ i, i < 20 → value x b (get s i) = p.coeff i

def cov (f g r v : Stream) :=
  (List.range 20).all fun i => certify (part f g i) (get r i) (load 1073741824 v i)

lemma cov_sound [CharP F 19] {f g r v : Stream} {p q : F[X]}
    (h : cov f g r v = true) (hf : models x b f p) (hg : models x b g q) :
    models x b r (p*q) := by
  simp only [cov,List.all_eq_true,List.mem_range] at h
  intro i hi
  rw [cert_ok x b (h i hi),part,row_eval x b _ _ _ _ (by omega) le_rfl,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k) i]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hf _ (by omega),hg _ (by omega)]

end Duo
end MF01.Terms19.ColPack
