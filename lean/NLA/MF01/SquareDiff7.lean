import NLA.MF01.TwoCases7
import NLA.MF01.JetDifference19

/-! Finite differences for the two adjustable coefficients of the
square chart. No power series convergence is required. -/
open IsLocalRing
namespace MF01.Whole7
open Terms19 (Point Mon)
open JetDifference (First)

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

lemma diff_pow {d x y : R} {a : ResidueField R} (hd : π d=0)
    (h : First d x y a) (n : ℕ) :
    First d (x^n) (y^n) (n * (π y)^(n-1) * a) := by
  induction n with
  | zero => simpa using First.const d (1:R)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have g := ih.mul h hd
    rw [map_pow] at g
    convert g using 1
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ];ring

def base (j : ℤ) (m : Mon) : ℤ :=
  0^m.y * (2*j)^m.z * (j^2+2)^m.w

def dx (j : ℤ) (m : Mon) : ℤ :=
  base j m * m.a * (2*j)^(m.a-1)

def dy (j : ℤ) (m : Mon) : ℤ :=
  base j m * (2*j)^m.a * m.b

def deriv (f : ℤ → Mon → ℤ) (j : ℤ) : Terms → ℤ
  | [] => 0
  | t::ts => f j t.1 * t.2 + deriv f j ts

def squarePt (z u x y : R) : Point R :=
  ⟨z,2*u,u^2+2,2*u+x,1+y⟩

variable {z u x y s t d : R} {j : ℤ} {a b : ResidueField R}

lemma diff_val (hz : π z=0) (hu : π u=j) (hs : π s=0) (ht : π t=0)
    (hd : π d=0) (hx : First d x s a) (hy : First d y t b) (m : Mon) :
    First d (val (squarePt z u x y) m) (val (squarePt z u s t) m)
      (dx j m * a + dy j m * b) := by
  have h1 := diff_pow hd ((First.const d (2*u)).add hx) m.a
  have h2 := diff_pow hd ((First.const d 1).add hy) m.b
  have h := (h1.mul h2 hd).smul (z^m.y*(2*u)^m.z*(u^2+2)^m.w)
  simp only [map_pow,map_mul,map_add,map_one,map_ofNat,hz,hu,hs,ht,zero_add,add_zero,
    one_pow] at h
  simp only [val,squarePt,dx,dy,base,Int.cast_mul,Int.cast_pow,Int.cast_zero,
    Int.cast_ofNat,Int.cast_add,Int.cast_natCast]
  rw [mul_assoc (z^m.y*(2*u)^m.z*(u^2+2)^m.w),mul_assoc (z^m.y*(2*u)^m.z*(u^2+2)^m.w)]
  convert h using 1
  ring

lemma diff_eval (hz : π z=0) (hu : π u=j) (hs : π s=0) (ht : π t=0)
    (hd : π d=0) (hx : First d x s a) (hy : First d y t b) (f : Terms) :
    First d (eval (squarePt z u x y) f) (eval (squarePt z u s t) f)
      (deriv dx j f * a + deriv dy j f * b) := by
  induction f with
  | nil => simpa [eval,deriv] using First.const d (0:R)
  | cons v vs ih =>
    have h := ((diff_val hz hu hs ht hd hx hy v.1).mul (First.const d v.2) hd).add ih
    rw [eval,eval]
    simp only [deriv,Int.cast_add,Int.cast_mul]
    convert h using 1
    rw [map_intCast]
    ring

def coeffD (f : ℤ → Mon → ℤ) (j : ℤ) (i : ℕ) :=
  deriv f j (layer raw.g i).flat

lemma diff_row (hz : π z=0) (hu : π u=j) (hs : π s=0) (ht : π t=0)
    (hd : π d=0) (hx : First d x s a) (hy : First d y t b) (i : ℕ) :
    First d (value (squarePt z u x y) raw.g i) (value (squarePt z u s t) raw.g i)
      (coeffD dx j i * a + coeffD dy j i * b) := by
  simp only [value,coeffD,← Expr.at_flat]
  exact diff_eval hz hu hs ht hd hx hy _

end MF01.Whole7
