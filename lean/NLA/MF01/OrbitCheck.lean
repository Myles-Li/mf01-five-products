import NLA.MF01.OrbitValues
import NLA.MF01.ParamMeter
import NLA.MF01.LastBinomial

/-! Each row stores polynomials v, q, h over ℤ. The kernel verifies
    the integer identity a = v + B q + 13 h using the signed-radix
    size bound. Thus a(b)=v(b) in every field with B(b)=13=0. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
def radix : ℤ := 2^192

structure Witness where
  out : List ℤ
  quot : List ℤ
  lift : List ℤ

def raw (v : List ℤ) := literal radix v
def minus (a b : Record) := plus a (scale (-1) b)
def approve (r : Record) (v : Witness) :=
  check radix (minus (minus (minus r (raw v.out)) (times (raw B) (raw v.quot)))
    (scale 13 (raw v.lift)))

def valid (r : ℕ → Record) (v : ℕ → Witness) : ℕ → Bool
  | 0 => true
  | n+1 => valid r v n && approve (r n) (v n)

lemma valid_at {r : ℕ → Record} {v : ℕ → Witness} {n i : ℕ}
    (h : valid r v n=true) (hi : i<n) : approve (r i) (v i)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [valid,Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|he
    · subst i;exact h.2
    exact ih h.1 he

variable {F : Type*} [Field F] {x a b : F} {r s : Record}
abbrev Reads (x : F) (r : Record) (a : F) := Sound x radix r a

lemma sub_read (ha : Reads x r a) (hb : Reads x s b) : Reads x (minus r s) (a-b) := by
  have h := ha.plus' (hb.scale' (-1))
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at h
  exact h

lemma zero_read (x : F) : Reads x (raw []) 0 := lit x radix []

def sumR (f : ℕ → Record) : ℕ → Record
  | 0 => raw []
  | n+1 => plus (sumR f n) (f n)

lemma sum_checked {f : ℕ → Record} {v : ℕ → F} (n : ℕ)
    (h : ∀ i, i<n → Reads x (f i) (v i)) :
    Reads x (sumR f n) (∑ i ∈ Finset.range n, v i) := by
  induction n with
  | zero => simpa [sumR] using zero_read x
  | succ n ih =>
    rw [sumR,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).plus' (h n (by omega))

variable [CharP F 13]

lemma verified {v : Witness} (hb : val x B=0)
    (ha : Reads x r a) (hc : approve r v=true) : a=val x v.out := by
  have he := sub_read (sub_read (sub_read ha (lit x radix v.out))
    ((lit x radix B).times' (lit x radix v.quot))) ((lit x radix v.lift).scale' 13)
  have hz := he.zero hc
  rw [hb,zero_mul,sub_zero,Int.cast_ofNat,zero13,zero_mul,sub_zero] at hz
  exact sub_eq_zero.mp hz

end MF01.LastGate.Orbit
