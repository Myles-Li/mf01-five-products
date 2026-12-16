import NLA.MF01.JetFirst19
import NLA.MF01.JetActual19

/-! At a repeated quadratic root the residual derivative is injective
    for purely degree-theoretic reasons. The relation on the first
    two coefficients saves an explicit Jacobian determinant. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetDifference

variable {F : Type*} [Field F] {f g : F[X]}

lemma low_eq {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (he : ∀ i, i ≤ n → (f-g).coeff i=0) : f=g := by
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ n
  · exact he i hi
  exact coeff_eq_zero_of_natDegree_lt
    (((natDegree_sub_le _ _).trans (max_le hf hg)).trans_lt (by omega))

lemma unique_root (h2 : (2:F)≠0) {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (h0 : f.coeff 0=1) (h1 : g.coeff 0=1)
    (he : ∀ i, i ≤ n → (f^2).coeff i=(g^2).coeff i) : f=g := by
  have ht : ¬X ∣ f+g := by rw [X_dvd_iff,coeff_add,h0,h1,one_add_one_eq_two];exact h2
  have hu : X^(n+1) ∣ (f+g)*(f-g) := by
    rw [show (f+g)*(f-g)=f^2-g^2 by ring,X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,he i (by omega),sub_self]
  apply low_eq hf hg
  intro i hi
  exact X_pow_dvd_iff.mp (prime_X.pow_dvd_of_dvd_mul_left _ ht hu) i (by omega)

lemma injective_first (h2 : (2:F)≠0) {m s b D : F[X]}
    (hD : D.natDegree=1) (hd : D.coeff 0=1) (hm : m.natDegree ≤ 4)
    (hs : s.natDegree ≤ 16) (hb : b.natDegree ≤ 8)
    (h0 : m.coeff 0=0) (h1 : m.coeff 1=0)
    (hS : ∀ i, i≤18 → (2*D^2*s-m).coeff i=0)
    (hB : ∀ i, i≤9 → (2*D*b-s).coeff i=0) : m=0 ∧ s=0 ∧ b=0 := by
  have hs' : 2*D^2*s=m := by
    apply low_eq _ (hm.trans (by decide : 4 ≤ 18)) hS
    have ht : (2*D^2).natDegree ≤ 2 := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,hD,natDegree_ofNat]
    exact natDegree_mul_le_of_le ht hs
  have hb' : 2*D*b=s := by
    have hs2 : s.natDegree ≤ 9 := by
      by_cases h : m=0
      · have hd' : D≠0 := fun he => by rw [he,natDegree_zero] at hD;omega
        rw [h] at hs'
        rw [(mul_eq_zero.mp hs').resolve_left (mul_ne_zero (show (2:F[X])≠0 by
          intro he
          have ee := congrArg (eval (0:F)) he
          rw [eval_ofNat,eval_zero] at ee
          exact h2 ee) (pow_ne_zero _ hd')),
          natDegree_zero]
        decide
      exact (natDegree_le_of_dvd (show s ∣ m by rw [← hs']; exact dvd_mul_left _ _) h).trans
        (hm.trans (by decide))
    apply low_eq _ hs2 hB
    have ht : (2*D).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat,hD])
    exact natDegree_mul_le_of_le ht hb
  have e : m=(4*D^3)*b := by rw [← hs',← hb'];ring
  have hX : ¬X ∣ (4*D^3) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero D,
      hd,one_pow,mul_one,eval_ofNat,show (4:F)=2*2 by norm_num]
    exact mul_ne_zero h2 h2
  have hc : X^2 ∣ m := by
    rw [X_pow_dvd_iff]
    intro i hi
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl
    · exact h0
    exact h1
  rw [e] at hc
  have hx := prime_X.pow_dvd_of_dvd_mul_left _ hX hc
  have hz : b=0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd hx hn
    have hd' : D≠0 := fun he => by rw [he,natDegree_zero] at hD;omega
    have h4 : (4:F[X])≠0 := fun he => hX (by rw [he,zero_mul];exact dvd_zero _)
    rw [e,natDegree_mul (mul_ne_zero h4 (pow_ne_zero _ hd')) hn,natDegree_mul h4
      (pow_ne_zero _ hd'),natDegree_pow,hD] at hm
    rw [natDegree_X_pow] at hl
    omega
  rw [hz,mul_zero] at hb' e
  exact ⟨e,hb'.symm,hz⟩

end MF01.Hermite19.Jets
