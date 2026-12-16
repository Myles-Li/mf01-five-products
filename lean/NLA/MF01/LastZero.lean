import NLA.MF01.LastSquares

/-! The zero differential case has no hidden exceptional coordinate. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

namespace Core

theorem flat_case (r : Core F a b) (h : relative r.top (reflect 16 r.S)=0) :
    r.θ=0 ∧ r.gap.coeff 0=0 ∧ ∃ k : F, r.gap=C k*X^6*r.top ∧
      (6<r.top.natDegree → k=0) ∧
      (reflect 16 r.S)^2=(1-C (r.d^13)*X^13+C k*X^26)*r.top := by
  have hl : r.top.natDegree≤9 := natDegree_reflect_le.trans (max_le le_rfl r.degree.le)
  have hd : (1-C (r.d^13)*X^13).natDegree≤26 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];decide)))
  obtain ⟨k,hk⟩ := static_factor r.flow hl hd h
  have hz : C r.θ+r.gap*X=C k*X^7*r.top := by
    apply mul_left_cancel₀ (pow_ne_zero 19 X_ne_zero)
    linear_combination hk-r.flow.sqr
  have ht := congrArg (eval (0:F)) hz
  simp at ht
  have hg : r.gap=C k*X^6*r.top := by
    rw [ht,map_zero,zero_add] at hz
    apply mul_right_cancel₀ X_ne_zero
    linear_combination hz
  refine ⟨ht,?_,k,hg,?_,hk⟩
  · rw [hg,coeff_zero_eq_eval_zero]
    simp
  intro hu
  by_contra hn
  have hn' : r.top≠0 := ne_zero_of_natDegree_gt (show 0<r.top.natDegree by omega)
  have hdeg : r.gap.natDegree≤12 := natDegree_reflect_le.trans (max_le le_rfl r.prog.degG)
  rw [hg,mul_assoc,natDegree_mul (C_ne_zero.mpr hn) (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn'),
    natDegree_C,natDegree_X_pow_mul _ hn'] at hdeg
  omega

theorem flat_high (r : Core F a b) (h : relative r.top (reflect 16 r.S)=0)
    (hu : 6<r.top.natDegree) :
    r.d=1 ∧ r.θ=0 ∧ r.S^2=universal r.d r.θ r.D ∧
    ∃ N : F[X], r.top=(1-X)*N^2 := by
  obtain ⟨ht,-,k,hg,hk,he⟩ := r.flat_case h
  have hk' := hk hu
  have hs : r.S^2=universal r.d r.θ r.D := by
    rw [hk',map_zero,zero_mul,zero_mul,gap] at hg
    have he' := congrArg (reflect 12) hg
    rwa [reflect_reflect, reflect_zero,sub_eq_zero] at he'
  have hd : r.d=1 := by
    rcases r.cases with ⟨h1,-⟩|⟨h0,h2,_⟩
    · exact h1
    have hn : r.top.natDegree≤7 := rev_drop r.degree h2
    rw [h0,hk',zero_pow (by decide : 13≠0),map_zero,zero_mul,sub_zero,
      zero_mul,add_zero,one_mul] at he
    rw [← he,natDegree_pow] at hn hu
    omega
  refine ⟨hd,ht,hs,?_⟩
  rw [hd,hk'] at he
  have h' : (reflect 16 r.S)^2=(1-C ((1:F)^13)*X^13+C ((0:F)^13)*X^26)*r.top := by
    rwa [zero_pow (by decide : 13≠0)]
  obtain ⟨N,hN⟩ := ((static_squares h').resolve_left (by simp)).2
  exact ⟨N,by simpa [short] using hN⟩

end Core

theorem classify_static {V : ValuationSubring AlgClosureReal}
    [CharP (ResidueField V) 13] (r : Core (ResidueField V) a b)
    (h : relative r.top (reflect 16 r.S)=0) :
    (∃ N, r.top=N^2) ∨
      ∃ (t : ResidueField V) (N : (ResidueField V)[X]), r.d^2≠4*t ∧
        r.top=short r.d t*N^2 := by
  obtain ⟨-,-,k,-,-,he⟩ := r.flat_case h
  obtain ⟨t,ht⟩ := Hermite19.Pure.residue_power k (by decide : 13≠0)
  rw [← ht] at he
  rcases static_squares he with ⟨-,hN⟩|⟨hne,N,hN⟩
  · exact .inl hN
  exact .inr ⟨t,N,hne,hN⟩

end MF01.LastGate
