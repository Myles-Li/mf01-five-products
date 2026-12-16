import NLA.MF01.LastTail

/-! Necessary tests in just the reversed input U and two scalars d, θ.
All three last tests retain a single nonzero homogeneous pair. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

def pairTests (U : F[X]) (d θ : F) : Prop :=
  ∃ u v : F, (u≠0 ∨ v≠0) ∧
    (tailRow U d θ 2).atPair u v=0 ∧
    (tailRow U d θ 3).atPair u v=0 ∧
    2*(tailRow U d θ 5).atPair u v+slope U*(tailRow U d θ 4).atPair u v=0

def tests (U : F[X]) (d θ : F) : Prop :=
  (U^10).coeff 9=0 ∧
  (U^7).coeff 17=halfLift U d*(U^7).coeff 4 ∧
  (U^7).coeff 18=halfLift U d*(U^7).coeff 5 ∧
  θ=2*(halfLift U d*(U^7).coeff 6-(U^7).coeff 19) ∧
  2*(tailH U d θ).coeff 1=slope U*(tailH U d θ).coeff 0 ∧
  (tailH U d θ).coeff 5=0 ∧ pairTests U d θ

namespace Core

lemma low_coeff (r : Core F a b) {f : F[X]} (h : LowPart r.B (rem8 r.B f))
    {i : ℕ} (hl : 0< i) (hi : i<10) :
    (reflect 8 f*r.divB).coeff i =
      if 4≤ i then (reflect 4 (rem8 r.B f)*r.divB).coeff (i-4) else 0 := by
  have hr : X^10 ∣ (reflect 8 f*r.divB-C (f.coeff 8))-
      reflect 8 (rem8 r.B f)*r.divB := by
    obtain ⟨Q,hq⟩ := r.reciprocal
    refine ⟨C (f.coeff 8)*Q,?_⟩
    rw [rem8,reflect_sub,reflect_C_mul]
    linear_combination C (f.coeff 8)*hq
  have he := coeff_dvd_sub hr hi
  rw [coeff_sub,coeff_C,if_neg hl.ne',sub_zero,rev_pad 4 h.deg,
    mul_right_comm,coeff_mul_X_pow'] at he
  exact he

theorem tail_tests (r : Core F a b) : pairTests r.top r.d r.θ := by
  obtain ⟨u,v,hn,h⟩ := r.prog.root
  let R := rem8 r.B (lastForm r.S r.B r.L r.E u v)
  have hr : LowPart r.B R := h
  have he (i : ℕ) (hl : 0< i) (hi : i<6) :
      (tailRow r.top r.d r.θ i).atPair u v=
        if 4≤ i then (reflect 4 R*r.divB).coeff (i-4) else 0 := by
    rw [r.row_eq u v hl hi,r.low_coeff h hl (by omega)]
  refine ⟨u,v,hn,?_,?_,?_⟩
  · rw [he 2 (by decide) (by decide),if_neg (by decide : ¬4≤2)]
  · rw [he 3 (by decide) (by decide),if_neg (by decide : ¬4≤3)]
  rw [he 5 (by decide) (by decide),he 4 (by decide) (by decide),
    if_pos (by decide : 4≤5),if_pos (by decide : 4≤4),r.slope_eq,
    show 5-4=1 by decide,show 4-4=0 by decide,next_product,const_product,r.divB_zero,r.divB_next,
    coeff_reflect,coeff_reflect,revAt_le (by decide : 0≤4),revAt_le (by decide : 1≤4)]
  change 2*(R.coeff 4 * (-r.B.coeff 7)+R.coeff 3*1)+r.B.coeff 7*(R.coeff 4*1)=0
  linear_combination hr.skew

theorem all_tests (r : Core F a b) : tests r.top r.d r.θ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := r.root_tests
  obtain ⟨h₅,h₆⟩ := r.quotient_tests
  refine ⟨h₁,h₂,h₃,h₄,?_,?_,r.tail_tests⟩
  · rw [r.slope_eq,r.h_eq];exact h₅
  rw [r.h_eq];exact h₆

end Core
end MF01.LastGate
