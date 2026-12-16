import NLA.MF01.DigitExpr13

/-! Weight at most 36 in variables of weights 1,2,3,4,5.
After reading four exponents, the remaining one is uniquely determined. -/
namespace MF01.LastGate.ContactLift.Ends.Triple.Cert
open Digits13.Weighted
inductive Ix | x1 | x2 | x3 | x4 | x5
open Ix

def profile : Ix → ℕ × ℕ
  | x1 => (1,0)
  | x2 => (2,1)
  | x3 => (3,19)
  | x4 => (4,247)
  | x5 => (5,2470)

variable {F : Type*} [Field F] (x : Ix → F)

def grade : Grading F where
  mon w m y := ∃ i j k l t : ℕ, w=i+2*j+3*k+4*l+5*t ∧
    m=j+19*k+247*l+2470*t ∧ y=x x1^i*x x2^j*x x3^k*x x4^l*x x5^t
  one := ⟨0,0,0,0,0,rfl,rfl,by simp⟩
  times := by
    rintro _ _ _ _ _ _ ⟨i,j,k,l,t,rfl,rfl,rfl⟩ ⟨a,b,c,d,e,rfl,rfl,rfl⟩
    exact ⟨i+a,j+b,k+c,l+d,t+e,by omega,by omega,by simp only [pow_add];ring⟩

def readAt (w m : ℕ) :=
  let j := m%19
  let k := m/19%13
  let l := m/247%10
  let t := m/2470
  x x1^(w-(2*j+3*k+4*l+5*t))*x x2^j*x x3^k*x x4^l*x x5^t

lemma read_unique {w : ℕ} (hn : w≤36) : ∀ m y,(grade x).mon w m y → readAt x w m=y := by
  rintro m _ ⟨i,j,k,l,t,hw,hm,rfl⟩
  unfold readAt
  dsimp only
  have ht : m/2470=t := by omega
  have hl : m/247%10=l := by
    rw [show m/247=l+10*t by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hk : m/19%13=k := by
    rw [show m/19=k+13*(l+10*t) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hj : m%19=j := by omega
  rw [ht,hl,hk,hj,show w-(2*j+3*k+4*l+5*t)=i by omega]

theorem certify [CharP F 13] {k n w : ℕ} {f : Expr Ix} (hw : w≤36)
    (h : check k n w (Expr.run k profile f)=true) : Expr.ev x f=0 := by
  have hv : ∀ i,(grade x).mon (profile i).1 (profile i).2 (x i) := by
    intro i
    cases i with
    | x1 => exact ⟨1,0,0,0,0,rfl,rfl,by simp⟩
    | x2 => exact ⟨0,1,0,0,0,rfl,rfl,by simp⟩
    | x3 => exact ⟨0,0,1,0,0,rfl,rfl,by simp⟩
    | x4 => exact ⟨0,0,0,1,0,rfl,rfl,by simp⟩
    | x5 => exact ⟨0,0,0,0,1,rfl,rfl,by simp⟩
  exact (Expr.good x (grade x) k profile hv f).vanish h _ (read_unique x hw)

end MF01.LastGate.ContactLift.Ends.Triple.Cert
