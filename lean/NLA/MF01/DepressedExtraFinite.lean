import NLA.MF01.DepressedExtraProject

/-! Scalar expressions for substitution. Only the coefficients of
    U^3, U^7 and U^10 and short finite sums are required. -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F]

noncomputable def convAt (x y : ℕ → F) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), x i*y (k-i)

noncomputable def sAt (U : F[X]) (lam : F) (i : ℕ) :=
  if i≤16 then (U^7).coeff (16-i)-
    (if i≤3 then lam*(U^7).coeff (3-i) else 0) else 0

noncomputable def bAt (U : F[X]) (i : ℕ) :=
  if i≤8 then (U^10).coeff (8-i) else 0

noncomputable def lAt (U : F[X]) (lam : F) (i : ℕ) :=
  if 1 ≤ i ∧ i≤4 then
    ∑ j ∈ Finset.range (4-i+1), convAt (sAt U lam) (sAt U lam) (12-j)*(U^3).coeff (4-i-j)
  else 0

noncomputable def select (c : F) (b j e q : ℕ → F) : Quad F × Quad F :=
  let a (t : ℕ → F) (i : ℕ) := t i-t 8*b i
  let w (t : ℕ → F) := a t 3-c*a t 6
  (⟨a j 5,a e 5,a q 5⟩,⟨w j,w e,w q⟩)

noncomputable def finiteRows (U : F[X]) (lam : F) : Quad F × Quad F :=
  let s := sAt U lam
  let b := bAt U
  let l := lAt U lam
  select (U.coeff 3) b (fun i => convAt b b i-s i)
    (fun i => convAt s s i-convAt b l i) (convAt l l)

noncomputable def R (U : F[X]) (lam : F) :=
  resultant2 (finiteRows U lam).1 (finiteRows U lam).2

lemma mul_read (P Q : F[X]) : convAt P.coeff Q.coeff=(P*Q).coeff := by
  funext i
  rw [convAt,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*Q.coeff k)]

lemma trunc_read (P : F[X]) (n i : ℕ) :
    (P%ₘX^n).coeff i=if i<n then P.coeff i else 0 := by
  by_cases hi : i<n
  · rw [if_pos hi]
    exact coeff_dvd_sub (dvd_modByMonic_sub P _) hi
  have hd := degree_modByMonic_lt P (monic_X.pow n)
  rw [degree_X_pow,degree_lt_iff_coeff_zero] at hd
  rw [if_neg hi,hd _ (by omega)]

lemma s_read (U : F[X]) (lam : F) : sAt U lam=(sPoly U lam).coeff := by
  funext i
  rw [sAt,sPoly,coeff_reflect,trunc_read]
  by_cases hi : i≤16
  · rw [if_pos hi,revAt_le hi,if_pos (by omega : 16-i<17),mul_sub,mul_one,
      ← mul_assoc,mul_comm (U^7),coeff_sub,coeff_mul_X_pow',coeff_C_mul,
      show 16-i-13=3-i by omega]
    simp only [show 13≤16-i ↔ i≤3 by omega]
  rw [if_neg hi,revAt_eq_self_of_lt (by omega),if_neg (by omega)]

lemma b_read (U : F[X]) : bAt U=(bPoly U).coeff := by
  funext i
  rw [bAt,bPoly,coeff_reflect,trunc_read]
  by_cases hi : i≤8
  · rw [if_pos hi,revAt_le hi,if_pos (by omega)]
  rw [if_neg hi,revAt_eq_self_of_lt (by omega),if_neg (by omega)]

lemma l_read (U : F[X]) (lam : F) : lAt U lam=(lPoly U (sPoly U lam)).coeff := by
  funext i
  rw [lAt,lPoly,coeff_reflect,trunc_read,s_read,mul_read]
  by_cases hi : 1 ≤ i ∧ i≤4
  · rw [if_pos hi,revAt_le hi.2,if_pos (by omega),sq (sPoly U lam),← mul_read _ (U^3),convAt]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_reflect,revAt_le (by omega)]
  rw [if_neg hi]
  by_cases h : i≤4
  · rw [revAt_le h,if_neg (by omega)]
  rw [revAt_eq_self_of_lt (by omega),if_neg (by omega)]

lemma finite_eq (U : F[X]) (lam : F) :
    finiteRows U lam =
      let S := sPoly U lam
      let B := bPoly U
      let L := lPoly U S
      (LastGate.rows S B L (S^2-B*L) .fifth,crossRow S B L (S^2-B*L) (U.coeff 3)) := by
  simp only [finiteRows,l_read,b_read,s_read,mul_read,select,LastGate.rows,project,
    crossRow,dropDir,rem8,coeff_sub,coeff_C_mul,sq]

end MF01.LastGate.Depressed.Extra
