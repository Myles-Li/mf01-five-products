import Mathlib.Algebra.Polynomial.Expand
import NLA.MF01.JetSymmetricLinear19

open Polynomial
namespace MF01.Hermite19.Jets

variable {F : Type*} [Field F]

lemma quartic_tangent {u : F[X]} (du : u.natDegree≤4) (hu : u.coeff 0=0) :
    u=C (u.coeff 1)*X+C (u.coeff 2)*X^2+C (u.coeff 3)*X^3+C (u.coeff 4)*X^4 := by
  ext i
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hi : i≤4
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [hu]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),add_zero,add_zero,add_zero]

lemma quartic_at (p : F[X]) {u : F[X]} (du : u.natDegree≤4) (hu : u.coeff 0=0)
    (n : ℕ) :
    (p*u).coeff (n+4)=u.coeff 1*p.coeff (n+3)+u.coeff 2*p.coeff (n+2)+
      u.coeff 3*p.coeff (n+1)+u.coeff 4*p.coeff n := by
  conv_lhs => rw [quartic_tangent du hu]
  simp only [mul_add,← mul_assoc,coeff_add]
  rw [coeff_mul_X,coeff_mul_X_pow,coeff_mul_X_pow,coeff_mul_X_pow]
  simp only [coeff_mul_C]
  ring

lemma with_error (p u : F[X]) (g : F) (i k : ℕ) :
    (p*(u+C g*X^i)).coeff k=(p*u).coeff k+
      if i≤k then g*p.coeff (k-i) else 0 := by
  rw [mul_add,coeff_add,← mul_assoc]
  by_cases h : i≤k
  · rw [if_pos h]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel h,coeff_mul_X_pow,coeff_mul_C]
    exact mul_comm _ _
  rw [if_neg h,JetRadix.high_shift _ (by omega)]

lemma symmetric_coeff (s : F) (n i : ℕ) :
    ((1+X^2+C s*X^4)^n).coeff i=if 2 ∣ i then ((1+X+C s*X^2)^n).coeff (i/2) else 0 := by
  rw [← coeff_expand (by decide : 0<2)]
  simp only [map_pow,map_add,map_one,map_mul,expand_X,expand_C,← pow_mul]

lemma axial_coeff (n i : ℕ) :
    (((1:F[X])+X^4)^n).coeff i=if 4 ∣ i then (n.choose (i/4):F) else 0 := by
  rw [← coeff_one_add_X_pow,← coeff_expand (by decide : 0<4)]
  simp only [map_pow,map_add,map_one,expand_X]

namespace Cubic

lemma coefficient (s : F) (n k r : ℕ) (hr : r≤n+1) (hu : k<2*r) (hl : 2*(r-1)≤k) :
    ((1+X+C s*X^2)^n).coeff k=
      ∑ i ∈ Finset.range r, (((n-i).choose (k-2*i)):F)*(s^i*((n:ℕ).choose i:F)) := by
  let t (i : ℕ) := (C s*X^2)^i*(1+X)^(n-i)*((n:ℕ).choose i:F[X])
  have h (i : ℕ) : t i =
      (1+X)^(n-i)*C (s^i*((n:ℕ).choose i:F))*X^(2*i) := by
    dsimp only [t]
    rw [mul_pow,← pow_mul,map_mul,map_natCast,map_pow]
    ring
  have hs : ((1+X+C s*X^2)^n).coeff k=∑ i ∈ Finset.range r, (t i).coeff k := by
    rw [add_comm _ (C s*X^2),add_pow,finsetSum_coeff]
    symm
    apply Finset.sum_subset (Finset.range_mono hr)
    intro i hi hn
    rw [Finset.mem_range] at hn
    change (t i).coeff k=0
    rw [h]
    exact JetRadix.high_shift _ (by omega)
  rw [hs]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h]
  conv_lhs => rw [show k=k-2*i+2*i by omega,coeff_mul_X_pow]
  rw [coeff_mul_C,coeff_one_add_X_pow]

lemma lower4 (s : F) : ((1+X+C s*X^2)^4).coeff 4=1+12*s+6*s^2 := by
  rw [coefficient s 4 4 3 (by decide) (by decide) (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose];ring

lemma lower3 (s : F) : ((1+X+C s*X^2)^4).coeff 3=4+12*s := by
  rw [coefficient s 4 3 2 (by decide) (by decide) (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose];ring

lemma eighth (s : F) :
    ((1+X+C s*X^2)^9).coeff 8=9+252*s+1260*s^2+1260*s^3+126*s^4 := by
  rw [coefficient s 9 8 5 (by decide) (by decide) (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose];ring

end Cubic
end MF01.Hermite19.Jets
