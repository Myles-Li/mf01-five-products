import NLA.MF01.EndsTripleDeep

/-! Monic polynomial parts of square roots in arbitrary degree.
Only the unit 2 is needed in the coefficient ring. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends
variable {R : Type*} [CommRing R] [IsDomain R]
variable {P H : R[X]} {n : ℕ}

omit [IsDomain R] in
lemma descend_root (hu : IsUnit (2:R)) (P : R[X]) (hn : 0<n)
    (k : ℕ) (hk : k≤n) (H : R[X]) (hm : H.Monic) (hd : H.natDegree=n)
    (ht : ∀ i, n+k ≤ i → (H^2-P).coeff i=0) :
    ∃ W : R[X], W.Monic ∧ W.natDegree=n ∧ (W^2-P).natDegree<n := by
  induction k generalizing H with
  | zero =>
    refine ⟨H,hm,hd,?_⟩
    have h : (H^2-P).natDegree≤n-1 :=
      natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ht i (by omega))
    omega
  | succ k ih =>
    obtain ⟨a,ha⟩ := (hu.dvd : (2:R)∣ -(H^2-P).coeff (n+k))
    have hl : (C a*X^k).natDegree<H.natDegree :=
      (natDegree_C_mul_X_pow_le a k).trans_lt (by omega)
    apply ih (by omega) (H+C a*X^k) (hm.add_of_left (degree_lt_degree hl))
      ((natDegree_add_eq_left_of_natDegree_lt hl).trans hd)
    intro i hi
    rw [show (H+C a*X^k)^2-P=H^2-P+C (2*a)*(H*X^k)+C (a^2)*X^(k+k) by
      rw [map_mul,map_ofNat,map_pow,pow_add];ring,
      coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,if_neg (by omega),add_zero]
    by_cases he : i=n+k
    · rw [he,coeff_mul_X_pow,show H.coeff n=1 by rw [← hd];exact hm.coeff_natDegree,
        mul_one,← ha,add_neg_cancel]
    rw [ht i (by omega),coeff_mul_X_pow',if_pos (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i-k),mul_zero,add_zero]

theorem root_part (hu : IsUnit (2:R)) (hn : 0<n) (hp : P.Monic) (hd : P.natDegree=n+n) :
    ∃ W : R[X], W.Monic ∧ W.natDegree=n ∧ (W^2-P).natDegree<n := by
  apply descend_root hu P hn n le_rfl (X^n) (monic_X.pow n) (natDegree_X_pow n)
  intro i hi
  rw [coeff_sub,sq,← pow_add,coeff_X_pow]
  by_cases he : i=n+n
  · rw [if_pos he,he,← hd,hp.coeff_natDegree,sub_self]
  rw [if_neg he,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),sub_zero]

lemma unique_part {W : R[X]} (hu : (2:R)≠0) (hm : H.Monic) (hd : H.natDegree=n)
    (hw : W.Monic) (hn : W.natDegree=n) (h : (H^2-W^2).natDegree<n) : H=W := by
  have he : (H+W).natDegree=n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le hd.le hn.le) (by
      have h1 := hm.coeff_natDegree
      have h2 := hw.coeff_natDegree
      rw [hd] at h1
      rw [hn] at h2
      rw [coeff_add,h1,h2,one_add_one_eq_two];exact hu)
  have hne' : H+W≠0 := by
    intro h0
    apply hu
    have h1 := hm.coeff_natDegree
    have h2 := hw.coeff_natDegree
    rw [hd] at h1
    rw [hn] at h2
    have h3 := congrArg (fun p : R[X] => p.coeff n) h0
    rwa [coeff_add,h1,h2,one_add_one_eq_two,coeff_zero] at h3
  by_contra hne
  rw [sq_sub_sq,natDegree_mul hne' (sub_ne_zero.mpr hne),he] at h
  omega

omit [IsDomain R] in
lemma square_difference {S W : R[X]} {d : R}
    (hu : IsUnit (2:R)) (hs : S.natDegree≤n) (ht : S.coeff n=1)
    (hw : W.Monic) (hn : W.natDegree=n) (hh : C d∣S^2-W^2) : C d∣S-W := by
  rw [sq_sub_sq] at hh
  apply high_dvd (A:=S+W) (natDegree_add_le_of_degree_le hs hn.le)
  · have h := hw.coeff_natDegree
    rw [hn] at h
    rw [coeff_add,ht,h,one_add_one_eq_two];exact hu
  exact fun i => .inl ((C_dvd_iff_dvd_coeff _ _).mp hh _)

end MF01.LastGate.ContactLift.Ends
