import NLA.MF01.JetTransfer19

/-! At a square M = D² in characteristic 19 with D(0)=1, the
    inverse of the fourth root modulo X^10 is just D⁹.
    The resulting scalar obstruction works for either normalization. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetDifference JetRadix

variable {F : Type*} [Field F] [CharP F 19]

lemma inverse_nine {D Q : F[X]} (hq : Q.coeff 0=1)
    (h : ∀ i, i≤9 → (Q^2-D).coeff i=0) :
    X^10 ∣ Q*D^9-1 := by
  have h1 : X ∣ Q-1 := by rw [X_dvd_iff,coeff_sub,hq,coeff_one_zero,sub_self]
  have h2 : X^10 ∣ Q^19-1 := by
    have he := pow_dvd_pow_of_dvd h1 19
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    rw [sub_pow_char,one_pow] at he
    exact (pow_dvd_pow X (by decide : 10≤19)).trans he
  have h3 : X^10 ∣ Q^2-D := X_pow_dvd_iff.mpr (fun i hi => h i (by omega))
  have h4 := h3.trans (sub_dvd_pow_sub_pow (Q^2) D 9)
  rw [show Q*D^9-1=(Q^19-1)-Q*((Q^2)^9-D^9) by ring]
  exact dvd_sub h2 (dvd_mul_of_dvd_right h4 Q)

omit [CharP F 19] in
def RegularSquare (D : F[X]) (j : ℕ) : Prop :=
  ∀ v : F[X], v.natDegree≤2 → v.coeff 0=0 → (D*v).coeff j=0 → (D^9*v).coeff 9=0 → v=0

lemma linear_square {D Q m s b : F[X]} {j : ℕ} (h2 : (2:F)≠0)
    (hD : D.natDegree=2) (h0 : D.coeff 0=1) (hq : Q.coeff 0=1)
    (hqD : ∀ i, i≤9 → (Q^2-D).coeff i=0)
    (hr : RegularSquare D j)
    (hm : m.natDegree≤4) (hs : s.natDegree≤16) (hb : b.natDegree≤8)
    (hm0 : m.coeff 0=0) (hmj : m.coeff j=0)
    (hS : ∀ i, i≤18 → (2*D*s-m).coeff i=0)
    (hB : ∀ i, i≤9 → (2*Q*b-s).coeff i=0) : m=0 ∧ s=0 ∧ b=0 := by
  have h2p : (2:F[X])≠0 := by
    intro he
    have e := congrArg (Polynomial.eval (0:F)) he
    rw [Polynomial.eval_zero,eval_ofNat] at e
    exact h2 e
  have nd : D≠0 := fun he => by rw [he,natDegree_zero] at hD;omega
  have hdeg : (2*D).natDegree=2 := by rw [natDegree_mul h2p nd,natDegree_ofNat,hD]
  have hm' : 2*D*s=m := low_eq (natDegree_mul_le.trans (by rw [hdeg];omega))
    (hm.trans (by decide : 4≤18)) hS
  have dS : s.natDegree≤2 := by
    by_cases he : s=0
    · rw [he,natDegree_zero];decide
    rw [← hm',natDegree_mul (mul_ne_zero h2p nd) he,hdeg] at hm
    omega
  have hcoeff (i : ℕ) (hi : m.coeff i=0) : (D*s).coeff i=0 := by
    rw [← hm',mul_assoc,← map_ofNat (C (R:=F)) 2,coeff_C_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left h2
  have hX : X^10 ∣ 2*Q*b-s := X_pow_dvd_iff.mpr (fun i hi => hB i (by omega))
  have hY : X^10 ∣ 2*b-D^9*s := by
    rw [show 2*b-D^9*s=D^9*(2*Q*b-s)-2*b*(Q*D^9-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hX _) (dvd_mul_of_dvd_right (inverse_nine hq hqD) _)
  have hzero : s=0 := by
    apply hr s dS _ (hcoeff j hmj)
    · have he := X_pow_dvd_iff.mp hY 9 (by decide)
      rw [coeff_sub,← map_ofNat (C (R:=F)) 2,coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree<9),mul_zero,zero_sub,neg_eq_zero] at he
      exact he
    have he := hcoeff 0 hm0
    rwa [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero D,h0,
      one_mul,← coeff_zero_eq_eval_zero s] at he
  rw [hzero,mul_zero] at hm'
  rw [hzero,mul_zero,sub_zero] at hY
  refine ⟨hm'.symm,hzero,?_⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i<10
  · have he := X_pow_dvd_iff.mp hY i hi
    rw [← map_ofNat (C (R:=F)) 2,coeff_C_mul] at he
    exact (mul_eq_zero.mp he).resolve_left h2
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end MF01.Hermite19.Jets
