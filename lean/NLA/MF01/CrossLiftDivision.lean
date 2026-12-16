import NLA.MF01.CrossLiftColumn
import NLA.MF01.CrossLiftScale

/-! Divide the scaled exact gap by the original octic. Uniqueness of
    the strictly positive quotient makes the valuation transfer exact. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {R : Type*} [CommRing R] [IsDomain R] {B A : R[X]}

omit [IsDomain R] in
lemma positive_div (hm : B.Monic) (hb : B.natDegree=8) (Z : R[X]) :
    ∃ T J : R[X], Z=B*T+J ∧ T.coeff 0=0 ∧ J.natDegree≤8 := by
  let Q := Z /ₘ B
  let c := Q.coeff 0
  refine ⟨Q-C c,Z%ₘB+B*C c,?_,by rw [coeff_sub,coeff_C_zero];exact sub_self _,?_⟩
  · have he : Z%ₘB+B*Q=Z := modByMonic_add_div _ _
    linear_combination -he
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_modByMonic_le Z hm).trans hb.le
  exact (natDegree_mul_C_le _ _).trans hb.le

lemma positive_unique (hb : B.natDegree=8) (ha : A.coeff 0=0)
    (hd : (B*A).natDegree≤8) : A=0 := by
  by_cases hn : A=0
  · exact hn
  rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<B.natDegree)) hn,hb] at hd
  rw [eq_C_of_natDegree_eq_zero (by omega : A.natDegree=0),ha,map_zero]

structure Tests (B P T J : R[X]) : Prop where
  low : X^13∣P-(B*T+J)
  degT : T.natDegree≤4
  zero : T.coeff 0=0
  skewT : 2*T.coeff 3=B.coeff 7*T.coeff 4
  degJ : J.natDegree≤8
  skewJ : J.coeff 7=B.coeff 7*J.coeff 8

variable {V : ValuationSubring AlgClosureReal} {r : LocalData V 13 13} {η : V} {Z : V[X]}

lemma scaled_quotient (hn : η≠0) (hg : r.S^2-r.P-C (r.z^26)*r.Q=C η*Z) :
    ∃ T J : V[X], r.L=C η*T ∧ r.E-C (r.z^26)*r.Q=C η*J ∧
      Z=r.B*T+J ∧ Tests r.B Z T J := by
  have hb : r.B.natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero r.prog.degB
    (by rw [r.prog.topB];exact one_ne_zero)
  have hm := monic_of_natDegree_le_of_coeff_eq_one 8 r.prog.degB r.prog.topB
  obtain ⟨T,J,hZ,ht,hj⟩ := positive_div hm hb Z
  rw [r.prog.quotient,hZ] at hg
  have hl : r.L=C η*T := by
    apply sub_eq_zero.mp
    apply positive_unique hb
    · rw [coeff_sub,coeff_C_mul,r.prog.zeroL,ht,mul_zero,sub_zero]
    rw [show r.B*(r.L-C η*T)=C η*J-(r.E-C (r.z^26)*r.Q) by linear_combination hg]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hj)
      ((natDegree_sub_le _ _).trans (max_le r.prog.degE
        ((natDegree_C_mul_le _ _).trans ((Balanced.degree_Q r).le.trans (by decide))))))
  have he : r.E-C (r.z^26)*r.Q=C η*J := by
    rw [hl] at hg
    linear_combination hg
  have hd := r.prog.degL
  rw [hl,natDegree_C_mul hn] at hd
  refine ⟨T,J,hl,he,hZ,⟨by rw [hZ,sub_self];exact dvd_zero _,hd,ht,?_,hj,?_⟩⟩
  · have hu := r.prog.skewL
    rw [hl,coeff_C_mul,coeff_C_mul] at hu
    apply mul_left_cancel₀ hn
    linear_combination hu
  have hu := r.prog.skewE
  rw [sub_eq_iff_eq_add.mp he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by decide : 6<7)),
    coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by decide : 6<8))] at hu
  apply mul_left_cancel₀ hn
  linear_combination hu

end MF01.LastGate.CrossLift
