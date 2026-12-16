import NLA.MF01.Whole7

/-! Compare signed coefficients by exact shifts in base two. -/
namespace MF01.Whole7
open Terms19 (Point)

def shiftCoeff : ℤ → ℕ → ℤ
  | .ofNat a,k => Int.ofNat (a <<< k)
  | .negSucc a,k => -(Int.ofNat ((a+1) <<< k))

lemma shiftCoeff_eq (a : ℤ) (k : ℕ) : shiftCoeff a k = a*2^k := by
  cases a with
  | ofNat a => simp [shiftCoeff,Nat.shiftLeft_eq]
  | negSucc a => simp [shiftCoeff,Nat.shiftLeft_eq,Int.negSucc_eq];ring

def quick (k : ℕ) : Terms → ℤ
  | [] => 0
  | u::v => shiftCoeff u.2 (k*key u.1) + quick k v

lemma quick_eq (k : ℕ) (t : Terms) : quick k t=pack (2^k) t := by
  induction t with
  | nil => rfl
  | cons u v ih => rw [quick,pack,ih,shiftCoeff_eq,pow_mul]

namespace Expr
def shiftCode (k : ℕ) : {n : ℕ} → Expr n → ℤ
  | _,leaf _ f => quick k f
  | _,add f g => shiftCode k f + shiftCode k g
  | _,mul f g => shiftCode k f * shiftCode k g

variable {n : ℕ}

lemma code_eq (k : ℕ) (e : Expr n) : shiftCode k e = code (2^k) e := by
  induction e with
  | leaf => exact quick_eq k _
  | add f g ih jh => rw [shiftCode,code,ih,jh]
  | mul f g ih jh => rw [shiftCode,code,ih,jh]

def fast (k : ℕ) (e f : Expr n) :=
  n≤25 && e.ok && f.ok && e.bound+f.bound < 2^k && shiftCode k e == shiftCode k f

theorem fast_sound {R : Type*} [CommRing R] (x : Point R)
    {k : ℕ} {e f : Expr n} (h : fast k e f=true) :
    atPoint x e=atPoint x f := by
  apply sound x (B:=2^k)
  simpa only [test,fast,code_eq,Nat.cast_pow,Nat.cast_two] using h

end Expr
end MF01.Whole7
