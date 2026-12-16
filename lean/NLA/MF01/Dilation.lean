import NLA.MF01.Six

/-! Homogeneous rescaling, including components of lower actual degree. -/

open Polynomial

namespace MF01

variable {K : Type*} [Field K] {P S B L E : K[X]} {n m : ℕ}

noncomputable def dil (z : K) (n : ℕ) (P : K[X]) :=
  C (z^(n-P.natDegree)) * P.scaleRoots z

lemma dil_deg (z : K) (n : ℕ) (P : K[X]) : (dil z n P).natDegree ≤ P.natDegree :=
  (natDegree_C_mul_le _ _).trans (natDegree_scaleRoots _ _).le

lemma dil_coeff (z : K) (h : P.natDegree ≤ n) (i : ℕ) :
    (dil z n P).coeff i = P.coeff i * z^(n-i) := by
  rw [dil,coeff_C_mul,coeff_scaleRoots]
  by_cases hi : P.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi,zero_mul,mul_zero,zero_mul]
  · rw [mul_left_comm,← pow_add,show n-P.natDegree+(P.natDegree-i)=n-i by omega]

lemma dil_mul (z : K) (hP : P.natDegree ≤ n) (hS : S.natDegree ≤ m) :
    dil z (n+m) (P*S) = dil z n P * dil z m S := by
  ext i
  rw [dil_coeff z (natDegree_mul_le_of_le hP hS),coeff_mul,coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b=i := Finset.mem_antidiagonal.mp hab
  rw [dil_coeff z hP,dil_coeff z hS]
  by_cases ha : P.natDegree < a
  · simp [coeff_eq_zero_of_natDegree_lt ha]
  by_cases hb : S.natDegree < b
  · simp [coeff_eq_zero_of_natDegree_lt hb]
  change P.coeff a * S.coeff b * z^(n+m-i) =
    P.coeff a * z^(n-a) * (S.coeff b * z^(m-b))
  rw [show n+m-i = (n-a)+(m-b) by omega,pow_add]
  ring

lemma dil_add (z : K) (hP : P.natDegree ≤ n) (hS : S.natDegree ≤ n) :
    dil z n (P+S) = dil z n P + dil z n S := by
  ext i
  rw [dil_coeff z (natDegree_add_le_of_degree_le hP hS),coeff_add,coeff_add,
    dil_coeff z hP,dil_coeff z hS,add_mul]

lemma dil_sub (z : K) (hP : P.natDegree ≤ n) (hS : S.natDegree ≤ n) :
    dil z n (P-S) = dil z n P - dil z n S := by
  ext i
  rw [dil_coeff z ((natDegree_sub_le _ _).trans (max_le hP hS)),coeff_sub,coeff_sub,
    dil_coeff z hP,dil_coeff z hS,sub_mul]

lemma dil_sq_sub (z : K) (hS : S.natDegree ≤ n) (hP : P.natDegree ≤ n+n) :
    (dil z n S)^2 - dil z (n+n) P = dil z (n+n) (S^2-P) := by
  rw [sq,sq,← dil_mul z hS hS,← dil_sub z (natDegree_mul_le_of_le hS hS) hP]

lemma Six.dilate (h : Six P S B L E) (z : K) :
    Six (dil z 32 P) (dil z 16 S) (dil z 8 B) (dil z 24 L) (dil z 32 E) := by
  have hg : (dil z 16 S)^2 - dil z 32 P = dil z 32 (S^2-P) := dil_sq_sub z h.degS h.degP
  have hj : (dil z 8 B)^2 - dil z 16 S = dil z 16 (B^2-S) := dil_sq_sub z h.degB h.degS
  have hL : L.natDegree ≤ 24 := h.degL.trans (by decide)
  have hE : E.natDegree ≤ 32 := h.degE.trans (by decide)
  refine ⟨(dil_deg _ _ _).trans h.degP,?_,(dil_deg _ _ _).trans h.degS,?_,
    (dil_deg _ _ _).trans h.degB,?_,?_,?_,?_,(dil_deg _ _ _).trans h.degL,?_,?_,
    (dil_deg _ _ _).trans h.degE,?_⟩
  · rw [dil_coeff z h.degP,h.topP]; simp
  · rw [dil_coeff z h.degS,h.topS]; simp
  · rw [dil_coeff z h.degB,h.topB]; simp
  · rw [hg]; exact (dil_deg _ _ _).trans h.degG
  · rw [hj]; exact (dil_deg _ _ _).trans h.degJ
  · rw [hg,h.quotient,dil_add z (natDegree_mul_le_of_le h.degB hL) hE,
      ← dil_mul z h.degB hL]
  · rw [dil_coeff z hL,h.zeroL,zero_mul]
  · rw [dil_coeff z hL,dil_coeff z h.degB,dil_coeff z hL,← mul_assoc,h.skewL]
    norm_num
    ring
  · rw [dil_coeff z hE,dil_coeff z h.degB,dil_coeff z hE,h.skewE]
    norm_num
    ring

end MF01
