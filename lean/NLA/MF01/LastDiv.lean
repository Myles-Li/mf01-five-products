import NLA.MF01.LastPowers

/-! In the first ten positions, multiplying by the cube of the reversed
nonic is division by the reversed octic. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

omit [CharP F 13] in
lemma rev_pad {f : F[X]} {n : ℕ} (m : ℕ) (h : f.natDegree≤n) :
    reflect (n+m) f=reflect n f*X^m := by
  simpa only [mul_one,reflect_one] using
    reflect_mul f 1 h (by simp : (1:F[X]).natDegree≤m)

omit [CharP F 13] in
lemma coeff_dvd_sub {f g : F[X]} {n i : ℕ}
    (h : X^n ∣ f-g) (hi : i<n) : f.coeff i=g.coeff i := by
  simpa only [coeff_sub,sub_eq_zero] using X_pow_dvd_iff.mp h i hi

omit [CharP F 13] in
lemma const_product (f g : F[X]) : (f*g).coeff 0=f.coeff 0*g.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

omit [CharP F 13] in
lemma next_product (f g : F[X]) :
    (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j)]
  simp [Finset.sum_range_succ]

namespace Core

noncomputable def divB (r : Core F a b) := r.top^3

noncomputable def divG (r : Core F a b) :=
  reflect 12 (r.S^2-universal r.d r.θ r.D)*r.divB

omit [CharP F 13] in
lemma divB_zero (r : Core F a b) : r.divB.coeff 0=1 := by
  have hu := r.top_const
  rw [coeff_zero_eq_eval_zero] at hu ⊢
  rw [divB,eval_pow,hu,one_pow]

theorem reciprocal (r : Core F a b) : X^10∣reflect 8 r.B*r.divB-1 := by
  obtain ⟨Q,hq⟩ := r.rootB
  obtain ⟨R,hr⟩ := frob_start r.top_const
  refine ⟨Q*r.divB+C ((r.top.coeff 1)^13)*X^3+X^16*R,?_⟩
  unfold divB
  linear_combination r.top^3*hq+hr

lemma divB_next (r : Core F a b) : r.divB.coeff 1= -r.B.coeff 7 := by
  have he := coeff_dvd_sub r.reciprocal (by decide : 1<10)
  rw [next_product,coeff_reflect,coeff_reflect,revAt_le (by decide : 0≤8),
    revAt_le (by decide : 1≤8),r.divB_zero] at he
  change r.B.coeff 8*r.divB.coeff 1+r.B.coeff 7*1=_ at he
  rw [r.prog.topB,coeff_one,if_neg (by decide : 1≠0),one_mul,mul_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem division (r : Core F a b) :
    X^10∣r.divG-(reflect 4 r.L+reflect 8 r.E*r.divB*X^4) := by
  rw [divG,r.prog.quotient,reflect_add,
    reflect_mul _ _ r.prog.degB r.prog.degL,rev_pad 4 r.prog.degE]
  obtain ⟨Q,hq⟩ := r.reciprocal
  refine ⟨Q*reflect 4 r.L,?_⟩
  linear_combination reflect 4 r.L*hq

theorem div_low (r : Core F a b) {i : ℕ} (hi : i<4) :
    r.divG.coeff i=r.L.coeff (4-i) := by
  have he := coeff_dvd_sub r.division (show i<10 by omega)
  rw [coeff_add,coeff_mul_X_pow',if_neg (by omega : ¬4≤ i),
    add_zero,coeff_reflect,revAt_le hi.le] at he
  exact he

theorem div_high (r : Core F a b) {i : ℕ} (hi : i<6) :
    r.divG.coeff (i+4)=(reflect 8 r.E*r.divB).coeff i := by
  have he := coeff_dvd_sub r.division (show i+4<10 by omega)
  rw [coeff_add,coeff_mul_X_pow] at he
  have hz : (reflect 4 r.L).coeff (i+4)=0 := by
    by_cases h : i=0
    · subst i
      rw [coeff_reflect,revAt_le (by decide : 0+4≤4)]
      exact r.prog.zeroL
    exact coeff_eq_zero_of_natDegree_lt
      (natDegree_reflect_le.trans_lt (max_lt (by omega) (r.prog.degL.trans_lt (by omega))))
  rwa [hz,zero_add] at he

theorem quotient_tests (r : Core F a b) :
    2*r.divG.coeff 1=r.B.coeff 7*r.divG.coeff 0 ∧ r.divG.coeff 5=0 := by
  constructor
  · rw [r.div_low (by decide : 1<4),r.div_low (by decide : 0<4)]
    exact r.prog.skewL
  · rw [r.div_high (by decide : 1<6),next_product,r.divB_zero,r.divB_next,
      coeff_reflect,coeff_reflect,revAt_le (by decide : 0≤8),revAt_le (by decide : 1≤8)]
    change r.E.coeff 8 * (-r.B.coeff 7)+r.E.coeff 7*1=0
    rw [r.prog.skewE]
    ring

end Core
end MF01.LastGate
