import NLA.MF01.LastIntegralRead

/-! Homogeneous linear constraints on the small differential polynomial.
No division at the singular integration index seven. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

noncomputable def lowRead (U Q : F[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (Q*U^5).coeff i/(6+i:F)*(U^4).coeff (n-i)

lemma read_coeff_low {U Q I : F[X]}
    (he : ∀ i<7, (Q*U^5).coeff i=(6+i:F)*I.coeff i)
    {n : ℕ} (hn : n<7) : lowRead U Q n=(I*U^4).coeff n := by
  rw [lowRead,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => I.coeff i*(U^4).coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hz : (6+i:F)≠0 := by
    have hh : ((↑(6+i:ℕ)):F)≠0 := fun h => (by omega : ¬13∣6+i)
      ((CharP.cast_eq_zero_iff F 13 _).mp h)
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hh
  rw [he i (by omega),mul_div_cancel_left₀ _ hz]

def driverTests (U Q : F[X]) (θ A : F) : Prop :=
  Q.coeff 0=6*θ ∧
  Q.coeff 1=2*U.coeff 1*θ+7*A ∧
  Q.coeff 2=(U.coeff 2+3*U.coeff 1^2)*θ-U.coeff 1*A ∧
  Q.natDegree≤6 ∧
  (U.natDegree≤6 → Q.natDegree≤2) ∧
  (U.natDegree≤7 → Q.natDegree≤4) ∧
  (U.natDegree≤8 → Q.natDegree≤5) ∧
  (∀ i : ℕ, (U^5*Q).coeff (7+13*i)=0) ∧
  lowRead U Q 6=θ*(U^3).coeff 6

namespace Core

theorem driver (r : Core F a b) :
    ∃ Q : F[X], relative r.top (reflect 16 r.S)=X^18*Q ∧
      reflect 16 r.S*Q=driving r.top r.prefixZ ∧
      driverTests r.top Q r.θ (r.gap.coeff 0) := by
  have h := r.flow
  obtain ⟨Q,he,hq⟩ := h.exists_driver
  obtain ⟨h0,h1,h2⟩ := h.first_three hq
  simp only [coeff_add,coeff_mul_X_zero,coeff_C,if_neg (by decide : 1≠0),
    coeff_mul_X,zero_add,add_zero] at h0 h1 h2
  have hu : r.top.natDegree≤9 := natDegree_reflect_le.trans (max_le le_rfl r.degree.le)
  refine ⟨Q,he,hq,h0,h1,h2,driver_lim he (relative_degree (by decide : 1≤9) hu h.deg),
    fun hh => driver_lim he (relative_six hh h.deg),
    fun hh => driver_lim he (relative_degree (by decide : 1≤7) hh h.deg),
    fun hh => driver_lim he (relative_degree (by decide : 1≤8) hh h.deg),
    gaps he,?_⟩
  rw [read_coeff_low (I:=r.prefixZ*r.top^12) (fun i hi => r.driver_coeff hq (by omega))
    (by decide : 6<7), r.read_H (by decide : 5<12),r.quotient_tests.2,add_zero]

theorem still_square (r : Core F a b) (hu : r.top.natDegree≤6)
    (ht : r.θ=0) (ha : r.gap.coeff 0=0) :
    ∃ k : F, (reflect 16 r.S)^2=(1-C (r.d^13)*X^13+C k*X^26)*r.top := by
  obtain ⟨Q,he,-,h0,h1,h2,-,hd,_⟩ := r.driver
  have hz : Q=0 := by
    simp only [ht,ha,mul_zero,zero_add,sub_zero] at h0 h1 h2
    ext i
    rw [coeff_zero]
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ 2< i := by omega
    rcases hi with rfl|rfl|rfl|hi
    · exact h0
    · exact h1
    · exact h2
    exact coeff_eq_zero_of_natDegree_lt ((hd hu).trans_lt hi)
  rw [hz,mul_zero] at he
  apply static_factor r.flow (hu.trans (by decide)) _ he
  exact (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];decide)))

end Core
end MF01.LastGate
