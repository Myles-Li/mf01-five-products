import NLA.MF01.ContactCubic

/-! If the output is a square, the polynomial part of the square root
is exact. At least one of the two contacts must gain two orders. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift

lemma diff_dvd {R : Type*} [CommRing R] {f A : R[X]} {n : ℕ}
    (h : f^(n+1)∣A) : f^n∣derivative A := by
  obtain ⟨B,rfl⟩ := h
  rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ n)) _)

variable {F K : Type*} [Field F] [CharP F 13] [Field K] {V : ValuationSubring K}
variable {P S B L E W : F[X]}

lemma exact_sq (h : Six P S B L E) (hp : P=W^2) : S^2=P := by
  rw [hp]
  by_contra hh
  have hg := h.degG
  rw [hp,sq_sub_sq] at hg
  have hm : S+W≠0 := fun e => hh (by rw [eq_neg_of_add_eq_zero_left e,neg_sq])
  have hn : S-W≠0 := sub_ne_zero.mpr fun e => hh (by rw [e])
  rw [natDegree_mul hm hn] at hg
  have h1 := coeff_eq_zero_of_natDegree_lt (by omega : (S+W).natDegree<16)
  have h2 := coeff_eq_zero_of_natDegree_lt (by omega : (S-W).natDegree<16)
  rw [coeff_add,h.topS] at h1
  rw [coeff_sub,h.topS] at h2
  apply two_unit13 (F:=F)
  linear_combination h1+h2

lemma square_value (c : AtUnit F 12 14) (he : c.S^2=c.P) :
    c.θ=0 ∧ T F∣c.S := by
  have hl := c.left
  have hr := c.right
  rw [← he,pow_mul X 6 2] at hl
  have h0 : X^6∣c.S := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp hl
  rw [← he] at hr
  have hi : X-1∣c.S := by
    by_contra hn
    have hc : IsCoprime (X-1) c.S :=
      (show Irreducible (X-1:F[X]) by simpa using irreducible_X_sub_C (1:F)).coprime_iff_not_dvd.mpr hn
    have hh := diff_dvd (n:=13) hr
    rw [derivative_sub,derivative_C,sub_zero,sq,derivative_mul,mul_comm (derivative c.S),
      ← mul_add,← two_mul,← C_ofNat] at hh
    have hy : (X-1)^13∣derivative c.S := cancel_scalar two_unit13
      ((show (X-1:F[X]).Monic by simpa using monic_X_sub_C (1:F)).pow 13)
      (hc.pow_left.dvd_of_dvd_mul_left hh)
    have hx := diff_dvd (n:=5) h0
    have hnz : derivative c.S≠0 := by
      intro hz
      have h := coeff_derivative c.S 15
      rw [hz,coeff_zero,c.prog.topS,one_mul] at h
      norm_num at h
      exact (by decide : ¬13∣16) ((CharP.cast_eq_zero_iff F 13 16).mp (by exact_mod_cast h.symm))
    have hd := natDegree_le_of_dvd (coprime01.pow.mul_dvd hx hy) hnz
    have hdeg := c.prog.degS
    have h' := natDegree_derivative_le c.S
    rw [(monic_X.pow 5).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 13),natDegree_X_pow,deg_right] at hd
    omega
  have ht : c.θ=0 := by
    have h1 : (X-1)∣C c.θ := (dvd_sub_right (dvd_pow hi (by decide : 2≠0))).mp
      ((dvd_pow_self _ (by decide : 14≠0)).trans hr)
    rw [← map_one C,dvd_iff_isRoot,IsRoot,eval_C] at h1
    exact h1
  rw [ht,map_zero,sub_zero,pow_mul (X-1) 7 2] at hr
  exact ⟨ht,coprime01.pow.mul_dvd h0
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp hr)⟩

theorem extra [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {W : (ResidueField V)[X]} (hp : c.reduce.P=W^2) :
    c.reduce.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ D, D.Monic ∧ D.natDegree=3 ∧ c.reduce.S=T (ResidueField V)*D ∧ (X∣D ∨ X-1∣D) := by
  have he := exact_sq c.reduce.prog.toSix hp
  obtain ⟨ht,D,hd⟩ := square_value c.reduce he
  have hm := monic_of_natDegree_le_of_coeff_eq_one 16 c.reduce.prog.degS c.reduce.prog.topS
  have h3 := natDegree_eq_of_le_of_coeff_ne_zero c.reduce.prog.degS
    (c.reduce.prog.topS.trans_ne one_ne_zero)
  rw [hd] at hm h3
  have hmD := monicT.of_mul_monic_left hm
  rw [monicT.natDegree_mul hmD,degreeT] at h3
  refine ⟨ht,he,D,hmD,by omega,hd,?_⟩
  by_contra! hn
  have h1 : Irreducible (X-1:(ResidueField V)[X]) := by
    simpa using irreducible_X_sub_C (1:ResidueField V)
  exact no_coprime c hd
    (((irreducible_X.coprime_iff_not_dvd.mpr hn.1).pow_left (m:=6)).mul_left
      (h1.coprime_iff_not_dvd.mpr hn.2).pow_left)

end MF01.LastGate.ContactLift
