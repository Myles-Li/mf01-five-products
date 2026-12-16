import NLA.MF01.JetTriLocal19

/-! Small exact Bézout certificates in the residue cubic algebra.
    Integer coordinates need only agree modulo 19 at this stage. -/
open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Ordinary
open JetRadix.Tri.Even Co

def congruent (p : Co) (k : ℤ) := p.c%19=k ∧ p.x%19=0 ∧ p.y%19=0

variable {F : Type*} [Field F] [CharP F 19] {v : F}

lemma checked {p : Co} {k : ℤ} (h : congruent p k) : atV v p=(k:F) := by
  have a := intmod (F:=F) p.c
  have b := intmod (F:=F) p.x
  have c := intmod (F:=F) p.y
  rw [h.1] at a
  rw [h.2.1,Int.cast_zero] at b
  rw [h.2.2,Int.cast_zero] at c
  rw [atV,← a,← b,← c,mul_zero,mul_zero,add_zero,add_zero]

def A0 := by19 (r19 0)
def A1 := r19 1
def A2 := r19 2
def A3 := r19 3
def B0 := by19 (tau 4)
def B1 := tau 5
def B2 := tau 6
def B3 := tau 7
def B4 := tau 8
def B5 := tau 9

def a0 : Co := ⟨11,14,8⟩
def a1 : Co := ⟨1,4,1⟩
def a2 : Co := ⟨0,18,14⟩
def a3 : Co := ⟨7,18,7⟩
def b0 : Co := ⟨13,6,5⟩
def b1 : Co := ⟨7,14,9⟩

local infixl:70 " *₃ " => Co.times
local infixl:65 " +₃ " => Co.plus

set_option maxRecDepth 12000

lemma invertible : congruent (determinant *₃ ⟨8,18,6⟩) 1 ∧
    congruent (A0 *₃ ⟨4,16,12⟩) 1 ∧ congruent (A3 *₃ ⟨14,6,4⟩) 1 := by
  unfold congruent
  decide +kernel

lemma nonvanish (hv : relation v) :
    atV v determinant≠0 ∧ atV v A0≠0 ∧ atV v A3≠0 := by
  have h {p q : Co} (he : congruent (p *₃ q) 1) : atV v p≠0 := by
    intro hn
    have e := checked (v:=v) he
    rw [at_times _ hv,hn,zero_mul,Int.cast_one] at e
    exact zero_ne_one e
  exact ⟨h invertible.1,h invertible.2.1,h invertible.2.2⟩

def l0 : Co := ⟨13,14,1⟩
def l1 : Co := ⟨5,10,1⟩

lemma simple : congruent (l0 *₃ A0 +₃ l1 *₃ B0) 1 ∧
    congruent (l0 *₃ A1 +₃ l1 *₃ B1) 0 := by
  unfold congruent
  decide +kernel

lemma joint : congruent (a0 *₃ A1 +₃ b0 *₃ B1) 1 ∧
    congruent (a0 *₃ A2 +₃ a1 *₃ A1 +₃ b0 *₃ B2 +₃ b1 *₃ B1) 0 ∧
    congruent (a0 *₃ A3 +₃ a1 *₃ A2 +₃ a2 *₃ A1 +₃ b0 *₃ B3 +₃ b1 *₃ B2) 0 ∧
    congruent (a1 *₃ A3 +₃ a2 *₃ A2 +₃ a3 *₃ A1 +₃ b0 *₃ B4 +₃ b1 *₃ B3) 0 ∧
    congruent (a2 *₃ A3 +₃ a3 *₃ A2 +₃ b0 *₃ B5 +₃ b1 *₃ B4) 0 ∧
    congruent (a3 *₃ A3 +₃ b1 *₃ B5) 0 := by
  unfold congruent
  decide +kernel

lemma low_kernel (hv : relation v) {X Y : F} (hY : Y≠0)
    (h : atV v A0*Y+atV v A1*X=0) (g : atV v B0*Y+atV v B1*X=0) : False := by
  have h0 := checked (v:=v) simple.1
  have h1 := checked (v:=v) simple.2
  simp only [at_plus,at_times v hv,Int.cast_one,Int.cast_zero] at h0 h1
  apply hY
  linear_combination atV v l0*h+atV v l1*g-Y*h0-X*h1

set_option maxHeartbeats 600000 in
lemma high_kernel (hv : relation v) {x y : F} (hy : y≠0)
    (h : atV v A1*y^2+atV v A2*y*x+atV v A3*x^2=0)
    (g : atV v B1*y^4+atV v B2*y^3*x+atV v B3*y^2*x^2+
      atV v B4*y*x^3+atV v B5*x^4=0) : False := by
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := joint
  have h0 := checked (v:=v) e0
  have h1 := checked (v:=v) e1
  have h2 := checked (v:=v) e2
  have h3 := checked (v:=v) e3
  have h4 := checked (v:=v) e4
  have h5 := checked (v:=v) e5
  simp only [at_plus,at_times v hv,Int.cast_one,Int.cast_zero] at h0 h1 h2 h3 h4 h5
  apply pow_ne_zero 5 hy
  linear_combination (atV v a0*y^3+atV v a1*y^2*x+atV v a2*y*x^2+atV v a3*x^3)*h+
    (atV v b0*y+atV v b1*x)*g-y^5*h0-y^4*x*h1-y^3*x^2*h2-y^2*x^3*h3-y*x^4*h4-x^5*h5

end MF01.Hermite19.Jets.Cubic.Ordinary
