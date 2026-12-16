import NLA.MF01.JetOriginal19
import NLA.MF01.PureShift19

/-! Recover the main table input directly from CollisionInput,
    including the two zero coefficients following the 19-term list. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {V : ValuationSubring K} (c : CollisionInput V)

set_option maxHeartbeats 800000 in
lemma fixed_low (j : ℕ) (hj : j≤8) :
    Axial.fixed.getD j 0=Pure.fixed (5+j) := by
  have h : ∀ i : Fin 9, Axial.fixed.getD i.val 0=Pure.fixed (5+i.val) := by decide +kernel
  exact h ⟨j,by omega⟩

set_option maxHeartbeats 2000000 in
lemma fixed_high (j : ℕ) (hj : 1 ≤ j) (hj' : j≤12) :
    19*(Axial.fixed.getD (8+j) 0 - Pure.fixed (13+j)) =
      3985034625*(-1)^j*((19:ℕ).choose (19-j):ℤ) := by
  have h : ∀ i : Fin 13, 1 ≤ i.val →
      19*(Axial.fixed.getD (8+i.val) 0-Pure.fixed (13+i.val)) =
      3985034625*(-1)^i.val*((19:ℕ).choose (19-i.val):ℤ) := by decide +kernel
  exact h ⟨j,by omega⟩ hj

lemma correction_high (j : ℕ) (hj : 1 ≤ j) (hj' : j≤12) :
    (c.b*3985034625)*(-c.z)^j*((19:ℕ).choose (19-j):V) +
      c.a*((Pure.fixed (13+j):V)*c.z^(8+j)) =
      c.z^(8+j)*c.a*(Axial.fixed.getD (8+j) 0:V) := by
  have he := congrArg (Int.cast (R:=V)) (fixed_high j hj hj')
  push_cast at he
  apply mul_left_cancel₀ (show (19:V)≠0 by norm_num)
  rw [show -c.z=(-1)*c.z by ring,mul_pow,pow_add]
  linear_combination - c.a*c.z^8*c.z^j*he -
    3985034625*(-1)^j*c.z^j*((19:ℕ).choose (19-j):V)*c.relation

variable {R : Type*} [CommRing R]

lemma fixed_coeff (z a : R) (i : ℕ) :
    (fixedPoly z a).coeff i =
      if i<5 then 0 else z^(i-5)*a*(Axial.fixed.getD (i-5) 0:R) := by
  rw [fixedPoly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i<5
  · rw [if_pos hi]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  rw [if_neg hi]
  by_cases hh : i-5 < 19
  · rw [Finset.sum_eq_single_of_mem (i-5) (Finset.mem_range.mpr hh),if_pos (by omega)]
    intro j _ hj
    exact if_neg (by omega)
  rw [List.getD,List.getElem?_eq_none (show Axial.fixed.length ≤ i-5 by
    rw [show Axial.fixed.length=19 by decide];omega)]
  simp only [Option.getD_none,Int.cast_zero,mul_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  exact if_neg (by omega)

lemma correction (i : ℕ) (hi : i≤25) :
    (C (c.b*3985034625)*(X+C (-c.z))^19+C c.a*taylor (-c.z) c.r).coeff (32-i) =
    (fixedPoly c.z c.a + C (c.b*3985034625)*X^13).coeff i := by
  rw [coeff_add,coeff_C_mul,coeff_C_mul,Pure.translate_rest c.fixed i hi,
    coeff_add,fixed_coeff,coeff_C_mul_X_pow]
  by_cases hl : i<13
  · rw [coeff_eq_zero_of_natDegree_lt
      (show ((X+C (-c.z))^19).natDegree < 32-i by rw [natDegree_pow,natDegree_X_add_C];omega),
      mul_zero,zero_add,if_neg (show ¬i=13 by omega),add_zero]
    by_cases he : i<5
    · rw [if_pos he,Pure.fixed,show i-4=0 by omega,Pure.raw,Int.cast_zero,zero_mul,mul_zero]
    rw [if_neg he,fixed_low _ (by omega),show 5+(i-5)=i by omega]
    ring
  rw [if_neg (show ¬i<5 by omega),coeff_X_add_C_pow]
  by_cases he : i=13
  · subst i
    rw [if_pos rfl,fixed_low _ (by decide)]
    norm_num only [Nat.reduceSub,Nat.reduceAdd,Nat.choose_self,Nat.cast_one,pow_zero]
    ring
  obtain ⟨j,rfl⟩ : ∃ j, i=13+j := ⟨i-13,by omega⟩
  rw [if_neg he,add_zero,show 32-(13+j)=19-j by omega,
    show 19-(19-j)=j by omega,show 13+j-5=8+j by omega]
  rw [← mul_assoc]
  exact correction_high c j (by omega) (by omega)

lemma reflect_linear [IsDomain R] (u : R) (n : ℕ) :
    reflect n ((X+C u)^n)=(1+C u*X)^n := by
  have he : reflect 1 (X+C u)=1+C u*X := by
    ext i
    rw [coeff_reflect,coeff_add,coeff_X,coeff_C,coeff_add,coeff_one,coeff_C_mul_X]
    by_cases hi : i≤1
    · rw [revAt_le hi]
      have h : i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl <;> norm_num
    rw [revAt_eq_self_of_lt (by omega)]
    simp [show i≠0 by omega,show i≠1 by omega,show ¬1=i by omega]
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have hd : (X+C u).natDegree ≤ 1 := (natDegree_X_add_C _).le
    have hp : ((X+C u)^n).natDegree ≤ n := by rw [natDegree_pow,natDegree_X_add_C,mul_one]
    rw [pow_succ,pow_succ,reflect_mul _ _ hp hd,ih,he]

lemma endpoint [IsDomain R] (z : R) (m : R[X]) (hm : m.natDegree≤4) (i : ℕ) (hi : i≤32) :
    (X^9*((X+C (-(2*z)))^19*m)).coeff (32-i) =
    ((1+C (-(2*z))*X)^19*reflect 4 m).coeff i := by
  let f := (X+C (-(2*z)))^19
  have hd : f.natDegree ≤ 19 := by dsimp [f];rw [natDegree_pow,natDegree_X_add_C]
  have hx : reflect 9 (X^9:R[X])=1 := by rw [← reflect_one 9,reflect_reflect]
  have he : (reflect 32 (X^9*(f*m))).coeff i = (X^9*(f*m)).coeff (32-i) := by
    rw [coeff_reflect,revAt_le hi]
  rw [← he,show 32=9+(19+4:ℕ) from rfl,reflect_mul _ _ (natDegree_X_pow 9).le
    (natDegree_mul_le_of_le hd hm),hx,one_mul,reflect_mul _ _ hd hm]
  dsimp only [f]
  rw [reflect_linear]

noncomputable def localM := reflect 4 (taylor (-c.z) c.m)

theorem actual (i : ℕ) (hi : i≤25) :
    (Pure.translated c.z c.a (c.b*3985034625)
      (taylor (-c.z) c.m) (taylor (-c.z) c.r)).coeff (32-i) =
    (original c.z c.a (c.b*3985034625) (localM c)).coeff i := by
  rw [Pure.translated,coeff_add,correction c i hi,endpoint _ _
    (by rw [natDegree_taylor,c.degree]) i (by omega),original,localM,← coeff_add]

end MF01.Hermite19.Jets
