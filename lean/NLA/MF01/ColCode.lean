import NLA.MF01.ColPack

/-! Input compression solely for storage. Each decoded expression is verified
with the homogeneous radix checker. Untrusted high bits have no semantics. -/

namespace MF01.Terms19.ColPack
open Expr

structure Block where
  len : ℕ
  bits : ℕ

def expand (base n : ℕ) : ℕ → ℕ → Terms
  | 0, _ => []
  | k+1, t =>
    (decode n (t%1024), t/1024%base) :: expand base n k (t/(1024*base))

def word (base n : ℕ) (b : Block) : Expr n :=
  data n (expand base n b.len b.bits)

def up {n : ℕ} (i : ℕ) (m : Mon) (tail : Expr (n-i)) : Expr n :=
  if h : i ≤ n then
    (Nat.add_sub_of_le h) ▸ prod (data i [(m,1)]) tail
  else data n []

def slab (base : ℕ) : (n : ℕ) → List Block → Expr n
  | n, [] => data n []
  | n, z::zs => plus (word base n z) (up 4 ⟨0,0,0,1,0⟩ (slab base (n-4) zs))

def layers (base : ℕ) : (n : ℕ) → List (List Block) → Expr n
  | n, [] => data n []
  | n, z::zs => plus (slab base n z) (up 5 ⟨0,0,0,0,1⟩ (layers base (n-5) zs))

def small (n : ℕ) := layers 32 n
def wide (n : ℕ) := layers 1073741824 n

variable {F : Type*} [Field F] (x : Point F)

lemma const_value (m : ℕ) : applyAt x (data 0 [(unit,m)]) = (m:F) := by
  simp [applyAt,read,mon,unit]

def cert {n : ℕ} (e f z : Expr n) :=
  matchTest e (plus f (prod z (data 0 [(unit,19)])))

theorem cert_sound [CharP F 19] {n : ℕ} {e f z : Expr n} (h : cert e f z = true) :
    applyAt x e = applyAt x f := by
  have hz : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have he := sound x h
  rw [applyAt,applyAt,const_value,Nat.cast_ofNat,hz,mul_zero,add_zero] at he
  exact he

end MF01.Terms19.ColPack
