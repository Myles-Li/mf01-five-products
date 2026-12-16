import NLA.MF01.TwinsReverse
import NLA.MF01.CrossLiftNinth

/-! Use the actual endpoint as origin, so the right input has
only two coefficients and the left has four. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {P U : F[X]} {H j : F} {k : ℕ}

noncomputable def two (a b : F) := 1+C a*X+C b*X^2
noncomputable def four (a b c d : F) := two a b+C c*X^3+C d*X^4

lemma Side.sq_top (h : Side k P U H j) : (P^2).coeff 16=1 := by
  have hp := monic_of_natDegree_le_of_coeff_eq_one 8 h.degP h.topP
  have hp' := natDegree_eq_of_le_of_coeff_ne_zero h.degP (h.topP.trans_ne one_ne_zero)
  have hm := (hp.pow 2).coeff_natDegree
  rwa [hp.natDegree_pow,hp',show 2*8=(16:ℕ) by decide] at hm

variable [CharP F 13]

theorem Side.input {n : ℕ} {D : F[X]} (h : Side k P U H j) (hk : n+k=16)
    (hn : n<10) (hd : D.natDegree≤n)
    (he : ∀ i, i≤n → D.coeff i=(P^2).coeff (16-i)) : Read P U D H j := by
  have ht := h.sq_top
  apply h.read ((he 0 (Nat.zero_le _)).trans ht) (hd.trans_lt hn)
  rw [sq,← reflect_mul _ _ h.degP h.degP,← sq,X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,sub_eq_zero,coeff_reflect,revAt_le (by omega)]
  by_cases hi' : i≤n
  · exact (he i hi').symm
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi'))]
  exact h.vanish _ (by omega) (by omega)

theorem Side.right (h : Side 14 P U H j) : ∃ a b, Read P U (two a b) H j := by
  have ht := h.sq_top
  refine ⟨(P^2).coeff 15,(P^2).coeff 14,h.input (n:=2) (by decide) (by decide)
    (by unfold two;compute_degree) ?_⟩
  intro i hi
  interval_cases i <;> norm_num [two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,ht]

theorem Side.left (h : Side 12 P U H j) : ∃ a b c d, Read P U (four a b c d) H j := by
  have ht := h.sq_top
  refine ⟨(P^2).coeff 15,(P^2).coeff 14,(P^2).coeff 13,(P^2).coeff 12,
    h.input (n:=4) (by decide) (by decide) (by unfold four two;compute_degree) ?_⟩
  intro i hi
  interval_cases i <;> norm_num [four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,ht]

end MF01.LastGate.ContactLift.Ends.Twins
