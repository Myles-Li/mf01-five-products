import NLA.MF01.Six

/-! Use 4r rather than r so both truncated binomial expansions
have integer coefficients and work over any commutative ring. -/

open Polynomial
namespace MF01.Truncated19

variable {R : Type*} [CommRing R]

def leftRoot (x r : R) := x^5+2*r*x^4-2*r^2*x^3+4*r^3*x^2-10*r^4*x+28*r^5
def leftTerm (x r : R) := 168*x^4-192*r*x^3+324*r^2*x^2-560*r^3*x+784*r^4

def rightRoot (u s : R) := u^10+2*s*u^9-2*s^2*u^8+4*s^3*u^7-10*s^4*u^6+
    28*s^5*u^5-84*s^6*u^4+264*s^7*u^3-858*s^8*u^2+2860*s^9*u-9724*s^10
def rightLow (u s : R) := -3536*u^9+5304*s*u^8-11968*s^2*u^7+29920*s^3*u^6-
    77792*s^4*u^5+204204*s^5*u^4-528528*s^6*u^3+1308736*s^7*u^2
def rightHigh (u s : R) := -55621280*u+94556176*s

lemma left_sq (x r : R) : (leftRoot x r)^2 - x^9*(x+4*r) = r^6*leftTerm x r := by
  dsimp [leftRoot,leftTerm]
  ring

lemma right_sq (u s : R) :
    (rightRoot u s)^2 - u^19*(u+4*s) =
      (19*s^11)*rightLow u s + s^19*rightHigh u s := by
  dsimp [rightRoot,rightLow,rightHigh]
  ring

noncomputable def approx (r s c : R) :=
  leftRoot X (C r) * rightRoot (X-1) (C s) * (X-C c)

variable (r s c : R)

lemma left_top :
    (leftRoot X (C r)).natDegree ≤ 5 ∧ (leftRoot X (C r)).coeff 5 = 1 := by
  have h : (leftRoot X (C r) - X^5).natDegree ≤ 4 := by
    rw [show leftRoot X (C r) - X^5 =
        2*C r*X^4-2*(C r)^2*X^3+4*(C r)^3*X^2-10*(C r)^4*X+28*(C r)^5
        by dsimp [leftRoot];ring]
    compute_degree!
  have hh := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 4<5))
  rw [coeff_sub,sub_eq_zero,coeff_X_pow_self] at hh
  refine ⟨?_,hh⟩
  dsimp [leftRoot]
  compute_degree!

lemma right_top :
    (rightRoot (X-1) (C s)).natDegree ≤ 10 ∧ (rightRoot (X-1) (C s)).coeff 10 = 1 := by
  have h : (rightRoot (X-1) (C s) - (X-1)^10).natDegree ≤ 9 := by
    rw [show rightRoot (X-1) (C s) - (X-1)^10 =
        2*C s*(X-1)^9-2*(C s)^2*(X-1)^8+4*(C s)^3*(X-1)^7-10*(C s)^4*(X-1)^6+
        28*(C s)^5*(X-1)^5-84*(C s)^6*(X-1)^4+264*(C s)^7*(X-1)^3-
        858*(C s)^8*(X-1)^2+2860*(C s)^9*(X-1)-9724*(C s)^10
        by dsimp [rightRoot];ring]
    compute_degree!
  have hh := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 9<10))
  have hu : (X-1:R[X]).natDegree ≤ 1 := by compute_degree!
  rw [coeff_sub,sub_eq_zero,show (10:ℕ)=10*1 from rfl,coeff_pow_of_natDegree_le hu] at hh
  norm_num [coeff_X,coeff_one] at hh
  refine ⟨?_,hh⟩
  dsimp [rightRoot]
  compute_degree!

lemma approx_top : (approx r s c).natDegree ≤ 16 ∧ (approx r s c).coeff 16 = 1 := by
  obtain ⟨hl,hl'⟩ := left_top r
  obtain ⟨hr,hr'⟩ := right_top s
  have ht : (X-C c).natDegree ≤ 1 := by compute_degree!
  unfold approx
  refine ⟨natDegree_mul_le_of_le (natDegree_mul_le_of_le hl hr) ht,?_⟩
  rw [show (16:ℕ)=5+10+1 from rfl,coeff_mul_add_eq_of_natDegree_le
        (natDegree_mul_le_of_le hl hr) ht,
      coeff_mul_add_eq_of_natDegree_le hl hr,hl',hr']
  norm_num [coeff_X,coeff_C]

variable {F : Type*} [CommRing F] (π : R →+* F)

lemma approx_residue (hr : π r = 0) (hs : π s = 0) :
    (approx r s c).map π = X^5*(X-1)^10*(X-C (π c)) := by
  simp [approx,leftRoot,rightRoot,hr,hs]

end MF01.Truncated19
