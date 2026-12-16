import NLA.MF01.CrossLiftReduce

/-! The ninth row factors into a linear condition on the constant term
    and a scalar multiple of the discriminant of the cubic. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F]

def line (a b c : F) := a^3+2*a*b+7*c
def disc (a b c : F) := a^3*c+3*a^2*b^2+2*a*b*c+b^3+10*c^2
noncomputable def rev3 (a b c : F) := 1+C a*X+C b*X^2+C c*X^3

lemma reverse_exact {D : F[X]} (hm : D.Monic) (hd : D.natDegree=3) :
    reflect 3 D=rev3 (D.coeff 2) (D.coeff 1) (D.coeff 0) := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  ext i
  rw [rev3,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X,coeff_one]
  by_cases hi : i≤3
  · rw [coeff_reflect,revAt_le hi]
    interval_cases i <;> norm_num [ht]
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    (max_lt (by omega : 3 < i) (by omega : D.natDegree < i))),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  ring

variable [CharP F 13]

set_option maxHeartbeats 600000 in
lemma ninth_eq (a b c : F) : (rev3 a b c^7).coeff 9=7*line a b c*disc a b c := by
  rw [rev3,pow_shift_coeff,line,disc]
  simp only [quad_coeff]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-35*c^3+7*b^3*c+14*a*b*c^2+7*a*b^4+
    35*a^2*b^2*c+7*a^3*c^2+7*a^3*b^3+14*a^4*b*c)*(zero13 (F:=F))

lemma factors {a b c : F} (h : (rev3 a b c^7).coeff 9=0) :
    line a b c=0 ∨ disc a b c=0 := by
  have hn : (7:F)≠0 := by
    exact_mod_cast (show ((7:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
  rw [ninth_eq,mul_assoc] at h
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

lemma Face.factors {z : F} {D S B L E : F[X]} (h : Face z D S B L E) :
    line (D.coeff 2) (D.coeff 1) (D.coeff 0)=0 ∨
    disc (D.coeff 2) (D.coeff 1) (D.coeff 0)=0 := by
  have hn := h.ninth
  rw [reverse_exact h.monic h.degree] at hn
  exact CrossLift.factors hn

lemma two_axes {a b : F} (ha : a≠0) (hb : b≠0)
    (h : line a b 0=0 ∨ disc a b 0=0) : b=6*a^2 ∨ b= -3*a^2 := by
  rcases h with h|h
  · left
    apply mul_left_cancel₀ (mul_ne_zero (two_unit13 (F:=F)) ha)
    unfold line at h
    linear_combination h-a^3*(zero13 (F:=F))
  right
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  unfold disc at h
  linear_combination h

end MF01.LastGate.CrossLift
