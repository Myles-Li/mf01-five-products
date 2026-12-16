import NLA.MF01.CrossLiftDiff

open Polynomial
namespace MF01.LastGate.CrossLift.Diff
variable {R F : Type*} [CommRing R] [Field F] {ρ : R →+* F} {σ : R →+* R}
  {d : Diff ρ σ} {P A : R[X]} {Q B : F[X]}

lemma has.sum {ι : Type*} (s : Finset ι) (f : ι → R) (g : ι → F)
    (h : ∀ i, d.has (f i) (g i)) : d.has (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.const (map_zero σ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

lemma poly.add (h : d.poly P Q) (k : d.poly A B) : d.poly (P+A) (Q+B) := by
  intro i
  rw [coeff_add,coeff_add]
  exact (h i).add (k i)

lemma poly.sub (h : d.poly P Q) (k : d.poly A B) : d.poly (P-A) (Q-B) := by
  intro i
  rw [coeff_sub,coeff_sub]
  exact (h i).sub (k i)

lemma poly.mul (h : d.poly P Q) (k : d.poly A B) :
    d.poly (P*A) (Q*A.map ρ+P.map ρ*B) := by
  intro i
  rw [coeff_add,coeff_mul,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
  apply has.sum
  intro j
  rw [coeff_map,coeff_map]
  exact (h j.1).mul (k j.2)

lemma poly.sq (h : d.poly P Q) : d.poly (P^2) (C 2*(P.map ρ*Q)) := by
  rw [show C (2:F)*(P.map ρ*Q)=Q*P.map ρ+P.map ρ*Q by rw [map_ofNat];ring,pow_two]
  exact h.mul h

lemma has.C {x : R} {y : F} (h : d.has x y) : d.poly (Polynomial.C x) (Polynomial.C y) := by
  intro i
  rw [coeff_C,coeff_C]
  split
  · exact h
  exact d.const (map_zero σ)

lemma Xpow (d : Diff ρ σ) (n : ℕ) : d.poly (X^n) 0 := by
  intro i
  rw [coeff_X_pow,coeff_zero]
  split
  · exact d.const (map_one σ)
  exact d.const (map_zero σ)

lemma poly.deg (h : d.poly P Q) {n : ℕ} (hp : P.natDegree≤n) : Q.natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (h i).zero (coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi))

lemma choose_poly (d : Diff ρ σ) (P : R[X]) (k : ℕ) (hk : P.natDegree<k)
    (h : ∀ i, i<k → d.δ∣P.coeff i-σ (P.coeff i)) : ∃ Q : F[X], d.poly P Q := by
  have hd (i : ℕ) : d.δ∣P.coeff i-σ (P.coeff i) := by
    by_cases hi : i<k
    · exact h i hi
    rw [coeff_eq_zero_of_natDegree_lt (hk.trans_le (by omega : k≤ i)),map_zero,sub_zero]
    exact dvd_zero _
  choose c hc using hd
  refine ⟨∑ i ∈ Finset.range k, C (ρ (c i))*X^i,?_⟩
  intro i
  rw [finsetSum_coeff]
  by_cases hi : i<k
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),coeff_C_mul_X_pow,if_pos rfl]
    · exact ⟨_,hc i,rfl⟩
    intro j _ hj
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hj)]
  rw [Finset.sum_eq_zero (by
    intro j hj
    have := Finset.mem_range.mp hj
    rw [coeff_C_mul_X_pow,if_neg (by omega)])]
  exact d.const (by rw [coeff_eq_zero_of_natDegree_lt (hk.trans_le (by omega : k≤ i)),map_zero])

end MF01.LastGate.CrossLift.Diff
