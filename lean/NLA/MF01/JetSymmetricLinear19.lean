import NLA.MF01.JetCubicLinear19

/-! Linearization for a general quartic. The differential of the
    fourth root is read from M⁴ and that of the square root from M⁹.
    A single missing high equation is represented by g X^i. -/
open Polynomial
namespace MF01.Hermite19.Jets

variable {F : Type*} [Field F] [CharP F 19]
variable {M S Q U V W : F[X]}

lemma power_nineteen {f : F[X]} (h : f.coeff 0=1) : X^19 ∣ f^19-1 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have ht : X ∣ f-1 := by rw [X_dvd_iff,coeff_sub,h,coeff_one_zero,sub_self]
  have he := pow_dvd_pow_of_dvd ht 19
  rwa [sub_pow_char,one_pow] at he

lemma derivative_nine (hQ : Q.coeff 0=1) (hs : X^20 ∣ S^2-M) (hq : X^10 ∣ Q^2-S)
    (hs' : X^10 ∣ 2*S*V-U) (hq' : X^10 ∣ 2*Q*W-V) :
    X^10 ∣ 4*W-M^4*U := by
  have hp : X^10 ∣ Q^19-1 :=
    (pow_dvd_pow X (by decide : 10≤19)).trans (power_nineteen hQ)
  have hm : X^10 ∣ Q^4-M := by
    rw [show Q^4-M=((Q^2)^2-S^2)+(S^2-M) by ring]
    exact dvd_add (hq.trans (sub_dvd_pow_sub_pow _ _ _))
      ((pow_dvd_pow X (by decide : 10≤20)).trans hs)
  have ht : X^10 ∣ 4*Q^3*W-U := by
    rw [show 4*Q^3*W-U=(2*S*(2*Q*W-V)+(2*S*V-U))+4*Q*W*(Q^2-S) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hq' _) hs') (dvd_mul_of_dvd_right hq _)
  rw [show 4*W-M^4*U=Q^16*(4*Q^3*W-U)-4*W*(Q^19-1)+((Q^4)^4-M^4)*U by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hp _))
    (dvd_mul_of_dvd_left (hm.trans (sub_dvd_pow_sub_pow _ _ 4)) _)

lemma derivative_high (hS : S.coeff 0=1) (hv : V.coeff 0=0)
    (hs : X^20 ∣ S^2-M) (hs' : X^20 ∣ 2*S*V-U) :
    X^20 ∣ 2*V-M^9*U := by
  have hp : X^20 ∣ V*(S^19-1) := by
    rw [show (20:ℕ)=1+19 by rfl,pow_add,pow_one]
    exact mul_dvd_mul (X_dvd_iff.mpr hv) (power_nineteen hS)
  rw [show 2*V-M^9*U=S^18*(2*S*V-U)-2*(V*(S^19-1))+((S^2)^9-M^9)*U by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hs' _) (dvd_mul_of_dvd_right hp _))
    (dvd_mul_of_dvd_left (hs.trans (sub_dvd_pow_sub_pow _ _ 9)) _)

def SymmetricRegular {F : Type*} [Field F] (M : F[X]) (i j : ℕ) : Prop :=
  ∀ (U : F[X]) (g : F), U.natDegree≤4 → U.coeff 0=0 → U.coeff j=0 →
    (M^4*U).coeff 9=0 → (∀ k, 17≤k → k≤19 → (M^9*(U+C g*X^i)).coeff k=0) → U=0

omit [CharP F 19] in
lemma omit_one {p : F[X]} {i : ℕ} (h : ∀ k, k≤19 → k≠i → p.coeff k=0) :
    X^20 ∣ p-C (p.coeff i)*X^i := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,coeff_C_mul_X_pow]
  by_cases he : k=i
  · simp [he]
  rw [h k (by omega) he,if_neg (by omega),sub_self]

omit [CharP F 19] in
lemma high_right {f g : F[X]} {n k : ℕ} (h : X^n ∣ f-g) (hf : f.natDegree < k) (hk : k<n) :
    g.coeff k=0 := by
  have he := X_pow_dvd_iff.mp h k hk
  rwa [coeff_sub,coeff_eq_zero_of_natDegree_lt hf,zero_sub,neg_eq_zero] at he

lemma symmetric_linear {i j : ℕ} (hi : 17 ≤ i) (hr : SymmetricRegular M i j)
    (hS : S.coeff 0=1) (hQ : Q.coeff 0=1)
    (hs : X^20 ∣ S^2-M) (hq : X^10 ∣ Q^2-S)
    (du : U.natDegree≤4) (dv : V.natDegree≤16) (dw : W.natDegree≤8)
    (hu : U.coeff 0=0) (hj : U.coeff j=0) (hv : V.coeff 0=0)
    (dS : ∀ k, k≤19 → k≠i → (2*S*V-U).coeff k=0)
    (dQ : ∀ k, k≤9 → (2*Q*W-V).coeff k=0) :
    U=0 ∧ V=0 ∧ W=0 := by
  let g := (2*S*V-U).coeff i
  have hh : X^20 ∣ 2*S*V-(U+C g*X^i) := by rw [← sub_sub];exact omit_one dS
  have h1 := derivative_high hS hv hs hh
  have h2 := derivative_nine hQ hs hq
    (X_pow_dvd_iff.mpr (fun k hk => dS k (by omega) (by omega)))
    (X_pow_dvd_iff.mpr (fun k hk => dQ k (by omega)))
  have hU : U=0 := by
    apply hr U g du hu hj
    · apply high_right h2 _ (by decide)
      exact natDegree_mul_le.trans_lt (by rw [natDegree_ofNat];omega)
    intro k hl hk
    apply high_right h1 _ (by omega)
    exact natDegree_mul_le.trans_lt (by rw [natDegree_ofNat];omega)
  have hn : (2:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 2 (by decide)
  have nz (p : F[X]) (hp : p.coeff 0=1) : ¬X ∣ 2*p := by
    rw [X_dvd_iff,← map_ofNat (C (R:=F)) 2,coeff_C_mul,hp,mul_one]
    exact hn
  have hV : V=0 := by
    have h : X^17 ∣ 2*S*V := by
      rw [X_pow_dvd_iff]
      intro k hk
      simpa only [hU,sub_zero] using dS k (by omega) (by omega)
    by_contra he
    have hd := natDegree_le_of_dvd (prime_X.pow_dvd_of_dvd_mul_left _ (nz _ hS) h) he
    rw [natDegree_X_pow] at hd
    omega
  refine ⟨hU,hV,?_⟩
  have h : X^10 ∣ 2*Q*W := by
    rw [X_pow_dvd_iff]
    intro k hk
    simpa only [hV,sub_zero] using dQ k (by omega)
  by_contra he
  have hd := natDegree_le_of_dvd (prime_X.pow_dvd_of_dvd_mul_left _ (nz _ hQ) h) he
  rw [natDegree_X_pow] at hd
  omega

end MF01.Hermite19.Jets
