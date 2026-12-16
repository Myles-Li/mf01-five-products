import NLA.MF01.JetBucket19

/-! Accumulate digits at fixed T-degree before the large shifts.
    This changes the order of integer operations, not the checker. -/
namespace MF01.JetRadix

def place (w : ℤ) : ℕ → List ℤ → List ℤ
  | 0, [] => [w]
  | 0, h::t => (w+h)::t
  | i+1, [] => 0::place w i []
  | i+1, h::t => h::place w i t

def horner (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x+r*horner r xs

lemma place_value (r w : ℤ) (i : ℕ) (v : List ℤ) :
    horner r (place w i v) = w*r^i+horner r v := by
  induction i generalizing v with
  | zero => cases v <;> simp [horner,place,add_assoc]
  | succ i ih =>
    cases v with
    | nil => simp only [place,horner,ih,pow_succ];ring
    | cons h t => rw [place,horner,ih,horner,pow_succ];ring

def digits (B : ℤ) : Terms → List ℤ
  | [] => []
  | t::ts => place (t.2*B^(t.1.a+28*t.1.b)) t.1.t (digits B ts)

def fastPack (B : ℤ) (f : Terms) := horner (B^112) (digits B f)

lemma pack_eq (B : ℤ) (f : Terms) : fastPack B f=pack B f := by
  unfold fastPack
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [digits,place_value,ih,pack,key,mul_assoc,← pow_mul,← pow_add]

namespace Expr

def fastCode (B : ℤ) : {n : ℕ} → Expr n → ℤ
  | _,leaf _ f => fastPack B f
  | _,add f g => fastCode B f + fastCode B g
  | _,mul f g => fastCode B f * fastCode B g

variable {n : ℕ}

lemma code_eq (B : ℤ) (e : Expr n) : fastCode B e=code B e := by
  induction e with
  | leaf => exact pack_eq _ _
  | add _ _ hp hq => rw [fastCode,code,hp,hq]
  | mul _ _ hp hq => rw [fastCode,code,hp,hq]

def fast (B l : ℕ) (e f : Expr n) :=
  n≤27 && e.ok && f.ok && e.bound+f.bound < B &&
    (e.fastCode B-f.fastCode B) % ((B:ℤ)^(112*l)) == 0

lemma fast_eq (B l : ℕ) (e f : Expr n) : fast B l e f = test B l e f := by
  rw [fast,test,code_eq,code_eq]

end Expr

open Expr Axial

def System.quick (p : System) (rad n : ℕ) :=
  fast rad 26 (part p.data.s p.data.s n) (p.rhs n) &&
  fast rad 10 (part p.data.b p.data.b n) (scale 0 p.data.d (atDeg p.data.s n)) &&
  fast rad 1 (scale 0 (2*p.data.d) (atDeg (coeffs 1 p.data.l) n)) (skew p.data n) &&
  fast rad 1 (atDeg (coeffs 5 p.data.l) n) (atDeg p.data.r25 n)

theorem System.quick_eq (p : System) (rad n : ℕ) : p.quick rad n=p.testAt rad n := by
  simp only [System.quick,System.testAt,fast_eq]

end MF01.JetRadix
