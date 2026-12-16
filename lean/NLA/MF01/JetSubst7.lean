import NLA.MF01.JetAgree7
import NLA.MF01.Blocks7

/-! Substitute the square chart into a certified row. The auxiliary
table of mixed powers only needs to be correct in the target ring. -/
namespace MF01.Whole7.Jet
open Terms19 (Mon Point)
abbrev Powers := ℕ → ℕ → Terms

def tokens (n : ℕ) (bs : List Block) : Terms :=
  (blocks n bs).map fun t => (liftKey n (key t.1),t.2)

def scale : ℤ := 10656360
def quad : Expr 2 := .leaf 2 [(⟨2,0,0,0,0⟩,1),(⟨0,1,0,0,0⟩,2)]
def quadPow : (i : ℕ) → Expr (2*i)
  | 0 => .leaf 0 [(⟨0,0,0,0,0⟩,1)]
  | i+1 => .mul (quadPow i) quad

def atom (P : Powers) (m : Mon) (v : ℤ) : Expr (weight m) :=
  let w := v * scale^m.y * 2^m.z
  let t := Expr.leaf (m.y+m.z) [(⟨m.z,m.y,m.y,0,0⟩,w)]
  let r := Expr.mul t (quadPow m.w)
  let s := Expr.leaf (3*m.a+4*m.b) (P m.a m.b)
  (show m.y+m.z+2*m.w+(3*m.a+4*m.b) = weight m from (Nat.add_assoc _ _ _).symm) ▸ (Expr.mul r s)

def subst (P : Powers) (n : ℕ) : Terms → Expr n
  | [] => .leaf n []
  | t::ts =>
    let r := if h : weight t.1 = n then h ▸ atom P t.1 t.2 else .leaf n []
    .add r (subst P n ts)

variable {R : Type*} [CommRing R] (z u : R) {n : ℕ}

def Correct (P : Powers) (c d : R) : Prop :=
  ∀ i j, 3*i+4*j≤25 → eval (pt z u) (P i j)=c^i*d^j

lemma quad_pow (i : ℕ) : Expr.atPoint (pt z u) (quadPow i)=(u^2+2)^i := by
  induction i with
  | zero => simp [quadPow,Expr.atPoint,eval,val,pt]
  | succ i ih =>
    rw [quadPow,Expr.atPoint,ih,pow_succ (u^2+2) i]
    simp [quad,Expr.atPoint,eval,val,pt]

variable {P : Powers} {c d : R}

lemma atom_value (hp : Correct z u P c d) (m : Mon) (v : ℤ) (hm : weight m ≤ 25) :
    Expr.atPoint (pt z u) (atom P m v) =
    val ⟨scale*z,2*u,u^2+2,c,d⟩ m * (v:R) := by
  have castVal {i j : ℕ} (e : Expr i) (h : i=j) :
      Expr.atPoint (pt z u) (h ▸ e : Expr j) = Expr.atPoint (pt z u) e := by
    subst j
    rfl
  have hl : 3*m.a+4*m.b≤25 := by unfold weight at hm;omega
  unfold atom
  simp only [castVal,Expr.atPoint,quad_pow,hp _ _ hl]
  simp [eval,val,pt,mul_pow]
  ring

lemma subst_value (hp : Correct z u P c d) {f : Terms} (hn : n≤25)
    (hf : good n f=true) :
    Expr.atPoint (pt z u) (subst P n f) = eval ⟨scale*z,2*u,u^2+2,c,d⟩ f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hf
    have he := hf.1
    subst n
    rw [subst,Expr.atPoint,ih hf.2,eval]
    rw [dif_pos (rfl : weight t.1 = weight t.1)]
    exact congrArg (· + _) (atom_value z u hp t.1 t.2 hn)

end MF01.Whole7.Jet
