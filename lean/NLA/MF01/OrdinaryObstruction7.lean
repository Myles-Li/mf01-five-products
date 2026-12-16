import NLA.MF01.OrdinaryData7
import NLA.MF01.Triple7

open Polynomial
namespace MF01.Ord7
open Ordinary19

variable {F : Type*} [Field F] {B : F[X]}
variable (c : F)

lemma b_prop : (pol c b).natDegree = 8 ∧ (pol c b).coeff 8 = 1 := by
  have ht : (pol c b).coeff 8 = 1 := by rw [pol_coeff,b8.2];simp [val]
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (pol_bound c (by rw [b8.1]))
    (by rw [ht];exact one_ne_zero),ht⟩

lemma s_prop : (pol c s7).natDegree = 16 := by
  rw [s7,pol_mon]
  have hu : (X+1:F[X]) ≠ 0 := X_add_C_ne_zero 1
  have hc : (X-C c) ≠ 0 := X_sub_C_ne_zero c
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero 11 X_ne_zero) (pow_ne_zero 4 hu))
        (pow_ne_zero 1 hc),natDegree_mul (pow_ne_zero 11 X_ne_zero) (pow_ne_zero 4 hu),
      natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X,natDegree_X_sub_C,
      show (X+1:F[X]).natDegree = 1 from natDegree_X_add_C 1]

variable [CharP F 7]

lemma b_unique (hd : B.natDegree ≤ 8) (ht : B.coeff 8 = 1)
    (h : (B^2-X^11*(X+1)^4*(X-C c)).natDegree ≤ 6) :
    B = pol c b := by
  have h2 : (2:F) ≠ 0 := by
    exact_mod_cast (show (↑(2:ℕ):F) ≠ 0 from fun h => (by decide : ¬ 7 ∣ 2) ((CharP.cast_eq_zero_iff F 7 _).mp h))
  have hh := drop7 c (n:=7) approximation
  rw [pol_minus,pol_mul,s7,pol_mon,pow_one,← sq] at hh
  exact unique_eight h2 hd ht (b_prop c).1.le (b_prop c).2 (h.trans (by decide)) hh

lemma independent (hc : val c quad = 0) (x0 x1 x2 x3 x4 : F)
    (h : FirstOrder (pol c s7) (pol c b) (C x0*pol c (mon 10 8 2) + C x1*pol c (mon 8 8 2) +
      C x2*pol c (mon 1 8 2) + C x3*pol c (mon 22 8 0) + C x4*pol c hh)) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have hv := weighted_zero c (valid7 c valid0) (valid7 c valid1)
    (valid7 c valid2) (valid7 c valid3) (valid7 c valid4)
    x0 x1 x2 x3 x4 h (s_prop c) (b_prop c).1 (b_prop c).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check0
    have z := hv w0
    rw [dot7_sound c hc t0,dot7_sound c hc t1,dot7_sound c hc t2,
      dot7_sound c hc t3,dot7_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check1
    have z := hv w1
    rw [dot7_sound c hc t0,dot7_sound c hc t1,dot7_sound c hc t2,
      dot7_sound c hc t3,dot7_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check2
    have z := hv w2
    rw [dot7_sound c hc t0,dot7_sound c hc t1,dot7_sound c hc t2,
      dot7_sound c hc t3,dot7_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check3
    have z := hv w3
    rw [dot7_sound c hc t0,dot7_sound c hc t1,dot7_sound c hc t2,
      dot7_sound c hc t3,dot7_sound c hc t4] at z
    simpa using z
  · obtain ⟨t0,t1,t2,t3,t4⟩ := check4
    have z := hv w4
    rw [dot7_sound c hc t0,dot7_sound c hc t1,dot7_sound c hc t2,
      dot7_sound c hc t3,dot7_sound c hc t4] at z
    simpa using z

theorem obstruction (hc : c^2+c-1 = 0)
    (hd : B.natDegree ≤ 8) (ht : B.coeff 8 = 1)
    (hj : (B^2-X^11*(X+1)^4*(X-C c)).natDegree ≤ 6)
    (x0 x1 x2 x3 x4 : F)
    (h : FirstOrder (X^11*(X+1)^4*(X-C c)) B
      (C x0*(X^10*(X+1)^8*(X-C c)^2) + C x1*(X^8*(X+1)^8*(X-C c)^2) +
       C x2*(X*(X+1)^8*(X-C c)^2) + C x3*(X^22*(X+1)^8) + C x4*Sep7.h)) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have hq : val c quad = 0 := by
    norm_num [quad,val]
    linear_combination hc
  apply independent c hq
  rw [b_unique c hd ht hj] at h
  simpa only [s7,pol_mon,pol_hh,Sep7.h,pow_one,pow_zero,mul_one] using h

end MF01.Ord7
