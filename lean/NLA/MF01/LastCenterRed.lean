import NLA.MF01.LastCenterLaw

/-! A common two by two elimination, including the singular determinant. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]
namespace Relations
variable {b c d e f θ g : F}

theorem same (r : Relations b c d e f 0 g) (hg : g≠0) :
    e=4*b*c ∧ f= -4*b*d-2*c^2-2*b^3 ∧ c*(3*b*d+3*c^2-b^3)=0 := by
  obtain ⟨h1,h2,h9⟩ := r
  rw [balance,mul_zero,add_zero] at h1
  rw [moment,mul_zero,add_zero] at h2
  replace h1 := (mul_eq_zero.mp h1).resolve_right hg
  replace h2 := (mul_eq_zero.mp h2).resolve_right hg
  have he : e=4*b*c := by
    linear_combination 5*h1+(2*e+2*b*c)*(zero13 (F:=F))
  have hf : f= -4*b*d-2*c^2-2*b^3 := by
    linear_combination 3*h2+(f+b*d-c^2-b^3)*(zero13 (F:=F))
  refine ⟨he,hf,?_⟩
  rw [ninthC,he,hf] at h9
  linear_combination 11*h9+(16*b^3*c-4*b*c*d-4*c^3)*(zero13 (F:=F))

omit [CharP F 13] in
theorem normal (r : Relations b c d e f θ g) (ht : θ≠0) :
    Relations b c d e f 1 (g/θ) := by
  obtain ⟨h1,h2,h9⟩ := r
  refine ⟨?_,?_,h9⟩
  · unfold balance at h1 ⊢
    apply mul_right_cancel₀ ht
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht,mul_one,zero_mul]
    exact h1
  unfold moment at h2 ⊢
  apply mul_right_cancel₀ ht
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht,mul_one,zero_mul]
  exact h2

def delta (b w : F) := -6*w^2-2*b

def numE (b c d w : F) :=
  2*w^2*b*c+5*w*b^3-6*w*b*d+w*c^2-2*b^2*c+4*c*d

def numF (b c d w : F) :=
  -w^2*b^3-2*w^2*b*d-w^2*c^2+3*w*b^2*c+2*w*c*d+b^4-4*b^2*d+6*b*c^2

theorem solve (r : Relations b c d e f 1 g) :
    delta b g*e=numE b c d g ∧ delta b g*f=numF b c d g := by
  obtain ⟨h1,h2,-⟩ := r
  unfold balance at h1
  unfold moment at h2
  unfold delta numE numF
  constructor
  · linear_combination -4*g*h1+3*h2+
      (-2*g^2*e+b*e-2*g^2*b*c+3*g*d*b-b^2*c-c*d)*(zero13 (F:=F))
  linear_combination 5*b*h1-5*g*h2+
    (-2*g^2*f+b*f+2*g^2*b^3-g^2*b*d+2*g^2*c^2+4*g*b^2*c+
     g*c*d-2*b^4-2*b^2*d-2*b*c^2)*(zero13 (F:=F))

end Relations
end MF01.LastGate
