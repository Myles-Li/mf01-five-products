import NLA.MF01.RootFree19

/-! A formula for individual powers in sparse collision charts. -/

open Polynomial

namespace MF01.Hermite19

variable {F : Type*} [Field F]

lemma power_error_two {f g : F[X]} {d r : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (he : (f-g).natDegree ≤ r) (k : ℕ) :
    (f^(k+2)-g^(k+2)-C ((k:F)+2)*(f-g)*g^(k+1)).natDegree ≤ d*k+2*r := by
  induction k with
  | zero =>
    rw [show f^(0+2)-g^(0+2)-C (((0:ℕ):F)+2)*(f-g)*g^(0+1) = (f-g)^2 by
      norm_num [map_ofNat];ring]
    rw [natDegree_pow]
    omega
  | succ k ih =>
    rw [show f^(k+1+2)-g^(k+1+2)-C (((k+1:ℕ):F)+2)*(f-g)*g^(k+1+1) =
       (f^(k+2)-g^(k+2)-C ((k:F)+2)*(f-g)*g^(k+1))*g + (f^(k+2)-g^(k+2))*(f-g)
       by rw [Nat.cast_add,Nat.cast_one,map_add,map_add,map_one,map_add]; ring]
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le_of_le ih hg).trans
      rw [Nat.mul_succ]
      omega
    · apply (natDegree_mul_le_of_le (power_error hf hg he (k+1)) he).trans
      omega

lemma linear_power {g : F[X]} {j k n : ℕ} (hg : g.natDegree ≤ 32) (hj : j ≤ 32)
    (hn : 32*k + 2*j < n) (hj' : j ≤ n) (a : F) :
    ((g+C a*X^j)^(k+2)).coeff n =
      (g^(k+2)).coeff n + ((k:F)+2)*a * (g^(k+1)).coeff (n-j) := by
  have h1 : (C a*X^j).natDegree ≤ j := natDegree_C_mul_X_pow_le _ _
  have h2 : (g+C a*X^j).natDegree ≤ 32 :=
    natDegree_add_le_of_degree_le hg (h1.trans hj)
  have h3 : (g+C a*X^j-g).natDegree ≤ j := by rw [add_sub_cancel_left]; exact h1
  have h := coeff_eq_zero_of_natDegree_lt ((power_error_two h2 hg h3 k).trans_lt hn)
  rw [coeff_sub,sub_eq_zero,coeff_sub,sub_eq_iff_eq_add,add_sub_cancel_left,
    ← mul_assoc (C _) (C a),← map_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos hj'] at h
  rw [h,add_comm]

lemma simple_power (q : F) (j k n : ℕ) :
    ((X^32+C q*X^j)^k).coeff n =
      ∑ i ∈ Finset.range (k+1),
        if n = j*i + 32*(k-i) then q^i * (k.choose i : F) else 0 := by
  rw [add_comm,add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_assoc (C _),← pow_add,
    ← C_eq_natCast,coeff_mul_C,coeff_C_mul_X_pow]
  split <;> simp_all

lemma simple_degree (q : F) {j : ℕ} (hj : j ≤ 32) :
    (X^32+C q*X^j).natDegree ≤ 32 :=
  natDegree_add_le_of_degree_le (natDegree_X_pow_le _) ((natDegree_C_mul_X_pow_le _ _).trans hj)

lemma j9_sparse (q a b : F) {j : ℕ} (hj : j ≤ 32) :
    ((X^32+C q*X^j+C a*X^27+C b*X^19)^5).coeff 151 =
      ((X^32+C q*X^j)^5).coeff 151 + 5*a*((X^32+C q*X^j)^4).coeff 124 := by
  have h1 := simple_degree q hj
  have h2 : (X^32+C q*X^j+C a*X^27).natDegree ≤ 32 :=
    natDegree_add_le_of_degree_le h1 ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
  have h3 : (X^32+C q*X^j+C a*X^27+C b*X^19).natDegree ≤ 32 :=
    natDegree_add_le_of_degree_le h2 ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
  have h4 : ((X^32+C q*X^j+C a*X^27+C b*X^19) -
      (X^32+C q*X^j+C a*X^27)).natDegree ≤ 19 := by
    rw [add_sub_cancel_left]
    exact natDegree_C_mul_X_pow_le _ _
  have he := coeff_eq_zero_of_natDegree_lt ((power_error h3 h2 h4 4).trans_lt
    (by decide : 32*4+19 < 151))
  rw [coeff_sub,sub_eq_zero] at he
  have he' := linear_power h1 (by decide : 27 ≤ 32) (by decide : 32*3+2*27 < 151)
    (by decide) a
  rw [he]
  norm_num at he'
  exact he'

lemma s_sparse (q b : F) {j n : ℕ} (hj : j ≤ 32) (hn : 294 < n) :
    ((X^32+C q*X^j+C b*X^19)^10).coeff n =
      ((X^32+C q*X^j)^10).coeff n + 10*b*((X^32+C q*X^j)^9).coeff (n-19) := by
  have he := linear_power (simple_degree q hj) (by decide : 19 ≤ 32)
    (by omega : 32*8+2*19 < n) (by omega) b
  norm_num at he
  exact he

variable [CharP F 19]

lemma cast19_ne (n : ℕ) (hn : ¬19 ∣ n) : (n:F) ≠ 0 :=
  (CharP.cast_eq_zero_iff F 19 n).not.mpr hn

lemma first_sparse {j : ℕ} (hj : 28 ≤ j) (hj' : j ≤ 31)
    (q a b : F) (hq : q ≠ 0)
    (h : ((X^32+C q*X^j+C a*X^27+C b*X^19)^5).coeff 151 = 0) :
    a = 0 ∧ j ≠ 29 := by
  rw [j9_sparse q a b (by omega),simple_power,simple_power] at h
  have h5 : (5:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 5 (by decide))
  have h6 : (6:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 6 (by decide))
  have h4 : (4:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 4 (by decide))
  have h10 : (10:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 10 (by decide))
  have : j=28 ∨ j=29 ∨ j=30 ∨ j=31 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    norm_num [Finset.sum_range_succ,Nat.choose,mul_eq_zero,hq,h5,h6,h4,h10] at h
  all_goals simp [h]

lemma second_sparse {j : ℕ} (hj : 28 ≤ j) (hj' : j ≤ 31) (hne : j ≠ 29)
    (q b : F) (hq : q ≠ 0) (h : rootFree (X^32+C q*X^j+C b*X^19)) :
    j = 28 ∧ b = 0 := by
  obtain ⟨_,h17,h18,h19,_⟩ := h
  rw [s_sparse q b (by omega) (by decide),simple_power,simple_power] at h17 h18
  have h10 : (10:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 10 (by decide))
  have h9 : (9:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 9 (by decide))
  have h126 : (126:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 126 (by decide))
  have : j=28 ∨ j=30 ∨ j=31 := by omega
  rcases this with rfl|rfl|rfl
  · norm_num [Finset.sum_range_succ,Nat.choose,mul_eq_zero,hq,h10,h9] at h17
    exact ⟨rfl,h17⟩
  · norm_num [Finset.sum_range_succ,Nat.choose,mul_eq_zero,hq,h10] at h18
  · norm_num [Finset.sum_range_succ,Nat.choose,mul_eq_zero,hq,h10,h126] at h17
    rw [h17,map_zero,zero_mul,add_zero,rootCoeff,simple_power,simple_power] at h19
    norm_num [Finset.sum_range_succ,Nat.choose,mul_eq_zero,hq,h10] at h19
    exact (pow_ne_zero 19 (mul_ne_zero hq h10) h19.symm).elim

/-- At a collision, a single nonzero lower monomial of the quartic must
    be constant. Both perturbation coordinates then vanish. -/
theorem single_lower_term {i : ℕ} (hi : i < 4) (q a b : F) (hq : q ≠ 0)
    (h : rootFree ((X+C 0)^9*(X^19-C ((0:F)^19))*(X^4+C q*X^i) +
      (C (b*9)*X^19 + C (a*12)*X^27))) :
    i = 0 ∧ a = 0 ∧ b = 0 := by
  have hp : ((X+C 0)^9*(X^19-C ((0:F)^19))*(X^4+C q*X^i) +
      (C (b*9)*X^19 + C (a*12)*X^27)) =
      X^32+C q*X^(28+i)+C (a*12)*X^27+C (b*9)*X^19 := by
    rw [map_zero,add_zero,zero_pow (by decide),map_zero,sub_zero,pow_add]
    ring
  rw [hp] at h
  obtain ⟨ha,hj⟩ := first_sparse (by omega) (by omega) q (a*12) (b*9) hq h.1
  rw [ha,map_zero,zero_mul,add_zero] at h
  obtain ⟨h0,hb⟩ := second_sparse (by omega) (by omega) hj q (b*9) hq h
  have h9 : (9:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 9 (by decide))
  have h12 : (12:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 12 (by decide))
  exact ⟨by omega,(mul_eq_zero.mp ha).resolve_right h12,(mul_eq_zero.mp hb).resolve_right h9⟩

end MF01.Hermite19
