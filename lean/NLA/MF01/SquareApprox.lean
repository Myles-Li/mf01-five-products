import NLA.MF01.SquareError

/-! The polynomial part of the square root at infinity,
without division by anything except two. -/

open Polynomial
namespace MF01.SquareError

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] {M Q : R[X]} {n : ℕ}

structure Approx (M Q : R[X]) (n : ℕ) : Prop where
  deg : Q.natDegree ≤ n
  top : Q.coeff n = 1
  low : ∀ i, n ≤ i → (Q^2 - M).coeff i = 0

private lemma step (hu : IsUnit (2:R)) (hm : M.natDegree ≤ 2*n)
    (ht : M.coeff (2*n) = 1) (j : ℕ) (hj : j ≤ n) :
    ∃ Q : R[X], Q.natDegree ≤ n ∧ Q.coeff n = 1 ∧
      ∀ i, n+(n-j) ≤ i → (Q^2-M).coeff i = 0 := by
  induction j with
  | zero =>
    refine ⟨X^n,by simp,by simp,?_⟩
    intro i hi
    rw [coeff_sub,← pow_mul,Nat.mul_comm,coeff_X_pow]
    split_ifs with h
    · rw [h,ht,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
  | succ j ih =>
    obtain ⟨Q,hq,hqt,he⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := hu.exists_right_inv
    let k := n-(j+1)
    have hk : k < n := by omega
    let c := u * (Q^2-M).coeff (n+k)
    have hc : c+c = (Q^2-M).coeff (n+k) := by
      dsimp [c]
      rw [← two_mul,← mul_assoc,hu,one_mul]
    refine ⟨Q-C c*X^k,(natDegree_sub_le _ _).trans
      (max_le hq ((natDegree_C_mul_le _ _).trans (by simpa using hk.le))),?_,?_⟩
    · rw [coeff_sub,coeff_C_mul_X_pow,if_neg (by omega),sub_zero,hqt]
    intro i hi
    have hi' : n+k ≤ i := hi
    rw [show (Q-C c*X^k)^2-M =
          (Q^2-M)-C (c+c)*(Q*X^k)+C (c*c)*X^(k+k) by rw [map_mul C c c,map_add C c c,pow_add];ring,
        coeff_add,coeff_sub,coeff_C_mul_X_pow,if_neg (by omega),add_zero,
        coeff_C_mul,coeff_mul_X_pow',if_pos (by omega)]
    rcases hi'.eq_or_lt with h|h
    · rw [← h,Nat.add_sub_cancel,hqt,mul_one,hc,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i-k by omega),
          mul_zero,sub_zero,he i (by omega)]

theorem exists_approx (hu : IsUnit (2:R)) (hm : M.natDegree ≤ 2*n)
    (ht : M.coeff (2*n) = 1) : ∃ Q, Approx M Q n := by
  obtain ⟨Q,hq,hqt,he⟩ := step hu hm ht n le_rfl
  exact ⟨Q,hq,hqt,by simpa using he⟩

omit [IsDomain R] in
lemma Approx.reduce (π : R →+* F) (ha : Approx M Q n)
    (hu : IsUnit (2:R)) (hm : M.map π = X^(2*n)) :
    Q.map π = X^n := by
  have hq : (Q.map π).natDegree ≤ n := natDegree_map_le.trans ha.deg
  have ht : (Q.map π).coeff n = 1 := by rw [coeff_map,ha.top,map_one]
  have hh : C (0:F) ∣ Q.map π-X^n := by
    apply high_dvd (n:=n) (A:=Q.map π+X^n)
      (natDegree_add_le_of_degree_le hq (by simp))
    · rw [coeff_add,ht,coeff_X_pow_self,one_add_one_eq_two]
      simpa only [map_ofNat] using hu.map π
    intro i
    left
    rw [show (Q.map π+X^n)*(Q.map π-X^n) = (Q^2-M).map π by
      rw [Polynomial.map_sub,Polynomial.map_pow,hm,Nat.mul_comm,pow_mul];ring,
      coeff_map,ha.low _ (by omega),map_zero]
  rwa [map_zero,zero_dvd_iff,sub_eq_zero] at hh

end MF01.SquareError
