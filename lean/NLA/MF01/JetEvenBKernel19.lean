import NLA.MF01.JetExcludeRepeated19

/-! Two homogeneous Bézout identities over the residue field.
    In the last two rows J₃ = 5 J₂. -/
namespace MF01.Hermite19.Jets.Even

variable {F : Type*} [Field F]

def f (x y : F) := 14*y^5+7*y^4*x+16*y^3*x^2+12*y^2*x^3+8*y*x^4+17*x^5
def p (x y : F) := 16*y^7+6*y^6*x+8*y^5*x^2+12*y^4*x^3+10*y^3*x^4+
  10*y^2*x^5+9*y*x^6+15*x^7
def q (x y : F) := 6*y^7+7*y^6*x+3*y^5*x^2+14*y^4*x^3+18*y^3*x^4+
  18*y^2*x^5+y*x^6+8*x^7
def j1 (x y : F) := 18*y^2+4*y*x+17*x^2
def j2 (x y : F) := 11*y^2+13*y*x+3*x^2
def j3 (x y : F) := 17*y^2+8*y*x+15*x^2

variable [CharP F 19]

lemma prop_j (x y : F) : j3 x y=5*j2 x y := by
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  unfold j3 j2
  linear_combination -(2*y^2+3*x*y)*hp

lemma no_axes {x y : F} (hn : x≠0 ∨ y≠0) (he : f x y=0) : x≠0 ∧ y≠0 := by
  constructor
  · intro hx
    have h14 : (14:F)≠0 := by exact_mod_cast nonzero (F:=F) (n:=14) (by decide)
    exact (mul_ne_zero h14 (pow_ne_zero 5 (hn.resolve_left (not_not.mpr hx))))
      (by simpa [f,hx] using he)
  intro hy
  have h17 : (17:F)≠0 := by exact_mod_cast nonzero (F:=F) (n:=17) (by decide)
  exact (mul_ne_zero h17 (pow_ne_zero 5 (hn.resolve_right (not_not.mpr hy))))
    (by simpa [f,hy] using he)

set_option maxHeartbeats 1000000 in
lemma no_second {x y A B : F} (hy : y≠0) (he : f x y=0)
    (h2 : A*p x y+B*j2 x y=0) (h3 : A*q x y+B*j3 x y=0) :
    A=0 ∧ B=0 := by
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hj : j2 x y≠0 := by
    intro e
    apply pow_ne_zero 6 hy
    unfold f at he
    unfold j2 at e
    linear_combination (2*y-5*x)*he+(y^4-3*x*y^3+7*x^2*y^2+8*x^3*y+3*x^4)*e-
      (2*y^6-4*x*y^5+2*x^2*y^4+6*x^3*y^3+6*x^4*y^2+3*x^5*y-4*x^6)*hp
  have hr : q x y-5*p x y≠0 := by
    intro e
    apply pow_ne_zero 11 hy
    unfold f at he
    unfold p q at e
    linear_combination (-4*y^6-x*y^5+2*x^2*y^4+9*x^3*y^3-4*x^4*y^2+5*x^5*y-9*x^6)*he+
      (2*x*y^3-3*x^2*y^2-7*x^3*y-2*x^4)*e-
      (-3*y^11-10*x*y^10+7*x^2*y^9+31*x^3*y^8+17*x^4*y^7+27*x^5*y^6+
        20*x^6*y^5+21*x^7*y^4+17*x^8*y^3+23*x^9*y^2+30*x^10*y-x^11)*hp
  rw [prop_j] at h3
  have ha : A=0 :=
    (mul_eq_zero.mp (show A*(q x y-5*p x y)=0 by linear_combination h3-5*h2)).resolve_right hr
  rw [ha,zero_mul,zero_add] at h2
  exact ⟨ha,(mul_eq_zero.mp h2).resolve_right hj⟩

end MF01.Hermite19.Jets.Even
