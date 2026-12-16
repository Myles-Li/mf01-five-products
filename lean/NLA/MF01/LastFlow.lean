import NLA.MF01.LastBinomial

/-! Differential consequences of the common high rows. A multiplier of U
with zero derivative allows translations before forming the identities. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

structure ContactFlow (U W A Z : F[X]) : Prop where
  u : U.coeff 0=1
  w : W.coeff 0=1
  deg : W.natDegree≤16
  flat : derivative A=0
  start : A.coeff 0=1
  sqr : W^2=A*U+X^19*Z
  skew : Z.coeff 2=2*U.coeff 1*Z.coeff 1

namespace Core

noncomputable def gap (r : Core F a b) :=
  reflect 12 (r.S^2-universal r.d r.θ r.D)

lemma gap_next (r : Core F a b) : r.gap.coeff 1=2*r.top.coeff 1*r.gap.coeff 0 := by
  have h := r.quotient_tests.1
  have hs : r.divB.coeff 1=3*r.top.coeff 1 := by
    rw [divB,pow_succ,sq,next_product,next_product,const_product,r.top_const]
    ring
  rw [divG,next_product,const_product,r.divB_zero,← r.slope_eq,slope,← divB,hs] at h
  change 2*(r.gap.coeff 0*(3*r.top.coeff 1)+r.gap.coeff 1*1)=
    -(3*r.top.coeff 1)*(r.gap.coeff 0*1) at h
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination h-r.top.coeff 1*r.gap.coeff 0*(zero13 (F:=F))

theorem flow (r : Core F a b) :
    ContactFlow r.top (reflect 16 r.S) (1-C (r.d^13)*X^13) (C r.θ+r.gap*X) := by
  refine ⟨r.top_const,?_,natDegree_reflect_le.trans (max_le le_rfl r.prog.degS),?_,?_,?_,?_⟩
  · rw [coeff_reflect,revAt_le (by decide : 0≤16)]
    exact r.prog.topS
  · rw [map_sub,derivative_one,derivative_mul,derivative_C,derivative_X_pow,CharP.cast_eq_zero F 13,map_zero]
    ring
  · simp [coeff_zero_eq_eval_zero]
  · have he : reflect 32 (r.S^2-universal r.d r.θ r.D)=r.gap*X^20 := rev_pad 20 r.prog.degG
    rw [reflect_sub,sq,reflect_mul _ _ r.prog.degS r.prog.degS,← sq,
      rev_universal _ _ r.degree] at he
    rw [sub_eq_iff_eq_add.mp he,top]
    ring
  · rw [coeff_add,coeff_add,coeff_C,coeff_C,coeff_mul_X,coeff_mul_X]
    simpa using r.gap_next

end Core

noncomputable def relative (U W : F[X]) :=
  2*U*derivative W-derivative U*W

noncomputable def driving (U Z : F[X]) :=
  6*U*Z+(U*derivative Z-derivative U*Z)*X

namespace ContactFlow
variable {U W A Z : F[X]} (h : ContactFlow U W A Z)
include h

lemma relative_eq :
    W*relative U W=X^18*driving U Z := by
  have he := congrArg derivative h.sqr
  rw [derivative_pow,map_add,derivative_mul,h.flat,derivative_mul,derivative_X_pow] at he
  norm_num only [Nat.cast_ofNat,map_ofNat,show 2-1=1 by decide,pow_one,
    show 19-1=18 by decide] at he
  have hz : (13:F[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
  unfold relative driving
  linear_combination U*he-derivative U*h.sqr+X^18*U*Z*hz

theorem exists_driver : ∃ Q : F[X], relative U W=X^18*Q ∧ W*Q=driving U Z := by
  have hc : IsCoprime X W := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,h.w]
    exact one_ne_zero
  have hd : X^18∣relative U W := hc.pow_left.dvd_of_dvd_mul_left ⟨_,h.relative_eq⟩
  obtain ⟨Q,hq⟩ := hd
  refine ⟨Q,hq,mul_left_cancel₀ (pow_ne_zero 18 X_ne_zero) ?_⟩
  rw [mul_left_comm,← hq,h.relative_eq]

end ContactFlow
end MF01.LastGate
