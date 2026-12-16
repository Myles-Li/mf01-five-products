import NLA.MF01.TripleGrade

/-! Use the five nonleading coefficients of the local fifth-degree
polynomial. The tenth-degree polynomial is recovered by its high
square coefficients. -/
namespace MF01.LastGate.ContactLift.Ends.Triple.Cert
open Digits13.Weighted Ix
abbrev E := Expr Ix

def input (m : ℕ) (x : Ix) : E := if (profile x).1<m then 0 else .var x

def q (m : ℕ) : ℕ → E
  | 0 => input m x5
  | 1 => input m x4
  | 2 => input m x3
  | 3 => input m x2
  | 4 => input m x1
  | 5 => 1
  | _ => 0

def conv (f : ℕ → E) (k : ℕ) := Expr.addFirst (fun j => f j*f (k-j)) (k+1)

def p3 (m : ℕ) : E :=
  6*(conv (q m) 4*conv (q m) 9+
    conv (q m) 5*conv (q m) 8+
    conv (q m) 6*conv (q m) 7+
    conv (q m) 7*conv (q m) 6+
    conv (q m) 8*conv (q m) 5+
    conv (q m) 9*conv (q m) 4)

def p2 (m : ℕ) : E :=
  6*(p3 m*conv (q m) 9+
    conv (q m) 4*conv (q m) 8+
    conv (q m) 5*conv (q m) 7+
    conv (q m) 6*conv (q m) 6+
    conv (q m) 7*conv (q m) 5+
    conv (q m) 8*conv (q m) 4+
    conv (q m) 9*p3 m)

def p1 (m : ℕ) : E :=
  6*(p2 m*conv (q m) 9+
    p3 m*conv (q m) 8+
    conv (q m) 4*conv (q m) 7+
    conv (q m) 5*conv (q m) 6+
    conv (q m) 6*conv (q m) 5+
    conv (q m) 7*conv (q m) 4+
    conv (q m) 8*p3 m+
    conv (q m) 9*p2 m)

def p0 (m : ℕ) : E :=
  6*(p1 m*conv (q m) 9+
    p2 m*conv (q m) 8+
    p3 m*conv (q m) 7+
    conv (q m) 4*conv (q m) 6+
    conv (q m) 5*conv (q m) 5+
    conv (q m) 6*conv (q m) 4+
    conv (q m) 7*p3 m+
    conv (q m) 8*p2 m+
    conv (q m) 9*p1 m)

def p (m : ℕ) : ℕ → E
  | 0 => p0 m
  | 1 => p1 m
  | 2 => p2 m
  | 3 => p3 m
  | k => conv (q m) k

def g (m : ℕ) (k : ℕ) := conv (p m) k

def rel (m : ℕ) (second : Bool) : ℕ → E
  | 0 => g m 9
  | 1 => g m 8
  | 2 => g m 7
  | 3 => g m 6
  | 4 => if second then conv (q m) 3-p m 3 else g m 4-q m 4*g m 5
  | 5 => if second then conv (q m) 2-p m 2 else 0
  | _ => 0

def mono (w k : ℕ) : E :=
  let i := k/13
  let b := i%19
  let c := i/19%13
  let d := i/247%10
  let e := i/2470
  Expr.scalar (k%13) * Expr.var x1^(w-(2*b+3*c+4*d+5*e)) *
    Expr.var x2^b * Expr.var x3^c * Expr.var x4^d * Expr.var x5^e

def terms (w : ℕ) : List ℕ → E
  | [] => 0
  | i::l => mono w i+terms w l

structure Combination where
  u : E
  v : E
  w : E
  r : E
  s : E
  t : E

def Combination.poly (h : Combination) (m : ℕ) (b : Bool) :=
  h.u*rel m b 0+h.v*rel m b 1+h.w*rel m b 2+
  h.r*rel m b 3+h.s*rel m b 4+h.t*rel m b 5

def Proves (m : ℕ) (b : Bool) (k : ℕ) (a : Ix) (d : ℕ) :=
  ∃ (M : Combination) (s n w : ℕ), w≤36 ∧
    check s n w (Expr.run s profile (M.poly m b-g m k*Expr.var a^d))=true

variable {F : Type*} [Field F] [CharP F 13] {m k d : ℕ} {b : Bool} {a : Ix}
theorem Proves.zero (h : Proves m b k a d) (x : Ix → F)
    (hr : ∀ i, Expr.ev x (rel m b i)=0) : Expr.ev x (g m k)*x a^d=0 := by
  obtain ⟨M,s,n,w,hw,hc⟩ := h
  have he := certify x hw hc
  simp only [Combination.poly,Expr.ev_sub,Expr.ev_add,Expr.ev_mul,Expr.ev_pow,
    Expr.ev_var,hr,mul_zero,zero_add,zero_sub,neg_eq_zero] at he
  exact he

end MF01.LastGate.ContactLift.Ends.Triple.Cert
