import NLA.MF01.OrdinaryData
import NLA.MF01.Special19
import NLA.MF01.SepFactor

open Polynomial
namespace MF01

variable {F : Type*} [Field F] {B S T W : F[X]}

/-- There is only one monic degree-eight square-root approximation
with error of degree at most seven, including in positive characteristic
different from two. -/
lemma unique_eight (hu : (2:F) ≠ 0)
    (hb : B.natDegree ≤ 8) (hbt : B.coeff 8 = 1)
    (ht : T.natDegree ≤ 8) (htt : T.coeff 8 = 1)
    (h : (B^2-S).natDegree ≤ 7) (h' : (T^2-S).natDegree ≤ 7) : B=T := by
  have hh : C (0:F) ∣ B-T := by
    apply high_dvd (n:=8) (A:=B+T) (natDegree_add_le_of_degree_le hb ht)
    · rw [coeff_add,hbt,htt,one_add_one_eq_two]
      exact isUnit_iff_ne_zero.mpr hu
    intro i
    left
    rw [show (B+T)*(B-T) = (B^2-S)-(T^2-S) by ring,coeff_sub,
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (h'.trans_lt (by omega)),sub_zero]
  rwa [map_zero,zero_dvd_iff,sub_eq_zero] at hh

namespace Ordinary19

variable (c : F)

lemma b_prop : (pol c b).natDegree = 8 ∧ (pol c b).coeff 8 = 1 := by
  have ht : (pol c b).coeff 8 = 1 := by rw [pol_coeff,b8.2];simp [val]
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (pol_bound c (by rw [b8.1]))
    (by rw [ht];exact one_ne_zero),ht⟩

lemma s_prop : (pol c sqRoot).natDegree = 16 := by
  rw [sqRoot,pol_mono]
  have hu : (X-1:F[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hc : (X-C c) ≠ 0 := X_sub_C_ne_zero c
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero 5 X_ne_zero) (pow_ne_zero 10 hu))
        (pow_ne_zero 1 hc),natDegree_mul (pow_ne_zero 5 X_ne_zero) (pow_ne_zero 10 hu),
      natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X,natDegree_X_sub_C,
      show (X-1:F[X]).natDegree = 1 from natDegree_X_sub_C 1]

variable [CharP F 19]

lemma b_unique (hd : B.natDegree ≤ 8) (ht : B.coeff 8 = 1)
    (h : (B^2-X^5*(X-1)^10*(X-C c)).natDegree ≤ 6) :
    B = pol c b := by
  have h2 : (2:F) ≠ 0 := by
    exact_mod_cast (Hermite19.cast19_ne (F:=F) 2 (by decide))
  have hh := drop_bound c (n:=7) approximation
  rw [pol_minus,pol_mul,sqRoot,pol_mono,pow_one,← sq] at hh
  exact unique_eight h2 hd ht (b_prop c).1.le (b_prop c).2 (h.trans (by decide)) hh

lemma independent (hc : val c quint = 0) (x0 x1 x2 x3 x4 : F)
    (h : FirstOrder (pol c sqRoot) (pol c b) (C x0*(X^10*(X-1)^20*(X-C c)^0) +
      C x1*(X^19*(X-1)^0*(X-C c)^0) +
      C x2*(X^4*(X-1)^20*(X-C c)^2) +
      C x3*(X^10*(X-1)^9*(X-C c)^2) +
      C x4*(X^10*(X-1)^1*(X-C c)^2))) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have hv := weighted_zero c (Witness.sound c valid0) (Witness.sound c valid1)
    (Witness.sound c valid2) (Witness.sound c valid3) (Witness.sound c valid4)
    x0 x1 x2 x3 x4 h (s_prop c) (b_prop c).1 (b_prop c).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check0
    have z := hv w0
    rw [dotCheck_sound c hc t0,dotCheck_sound c hc t1,dotCheck_sound c hc t2,
      dotCheck_sound c hc t3,dotCheck_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check1
    have z := hv w1
    rw [dotCheck_sound c hc t0,dotCheck_sound c hc t1,dotCheck_sound c hc t2,
      dotCheck_sound c hc t3,dotCheck_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check2
    have z := hv w2
    rw [dotCheck_sound c hc t0,dotCheck_sound c hc t1,dotCheck_sound c hc t2,
      dotCheck_sound c hc t3,dotCheck_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check3
    have z := hv w3
    rw [dotCheck_sound c hc t0,dotCheck_sound c hc t1,dotCheck_sound c hc t2,
      dotCheck_sound c hc t3,dotCheck_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check4
    have z := hv w4
    rw [dotCheck_sound c hc t0,dotCheck_sound c hc t1,dotCheck_sound c hc t2,
      dotCheck_sound c hc t3,dotCheck_sound c hc t4] at z
    simpa using z

theorem obstruction (hc : Terms19.Packed.Sep.quintic 1 c = 0)
    (hd : B.natDegree ≤ 8) (ht : B.coeff 8 = 1)
    (hj : (B^2-X^5*(X-1)^10*(X-C c)).natDegree ≤ 6)
    (x0 x1 x2 x3 x4 : F)
    (h : FirstOrder (X^5*(X-1)^10*(X-C c)) B
      (C x0*(X^10*(X-1)^20)+C x1*X^19+C x2*(X^4*(X-1)^20*(X-C c)^2)+
       C x3*(X^10*(X-1)^9*(X-C c)^2)+C x4*(X^10*(X-1)*(X-C c)^2))) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have hq : val c quint = 0 := by
    rw [← hc]
    norm_num [quint,val,Terms19.Packed.Sep.quintic]
    ring
  apply independent c hq
  rw [b_unique c hd ht hj] at h
  simpa only [sqRoot,pol_mono,pow_one,pow_zero,mul_one] using h

end Ordinary19

namespace Special19

variable [CharP F 19]

theorem obstruction (hd : B.natDegree ≤ 8) (ht : B.coeff 8 = 1)
    (hj : (B^2-X^6*(X-1)^10).natDegree ≤ 6)
    (x0 x1 x2 x3 x4 x5 : F)
    (h : FirstOrder (X^6*(X-1)^10) B
      (C x0*(X^5*(X-1)^20)+C x1*(X^4*(X-1)^20)+C x2*(X^3*(X-1)^20)+
       C x3*X^19+C x4*(X^12*(X-1)^9)+C x5*(X^12*(X-1)))) :
    x0=10*x5 ∧ x1=4*x5 ∧ x2=7*x5 ∧ x3=2*x5 ∧ x4=14*x5 := by
  have h2 : (2:F) ≠ 0 := by
    exact_mod_cast (Hermite19.cast19_ne (F:=F) 2 (by decide))
  have hb : B = b := by
    obtain ⟨_,hd',ht',_⟩ := properties (F:=F)
    apply unique_eight h2 hd ht hd'.le ht' (hj.trans (by decide))
    rw [show b^2-X^6*(X-1)^10=(0:F[X]) by dsimp [b];ring,natDegree_zero]
    decide
  rw [hb] at h
  apply unique_relation
  simpa only [s,pow_zero,pow_one,mul_one] using h

end Special19
end MF01
