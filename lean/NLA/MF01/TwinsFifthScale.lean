import NLA.MF01.TwinsShorten

/-! At any nonzero divisor of the upper coefficient, the fifth row
is divisible by the full scale t. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P T M : V[X]} {t μ : V}

lemma Compare.fifth_at (h : Compare t 16 6 14 (P^2) T)
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (hn : T.natDegree<8)
    (h11 : IsUnit (11:V)) (hm : μ≠0) (he : T=C μ*M) :
    ∃ u : V, (P^2).coeff 5=μ*u ∧ M.coeff 5=t*u := by
  have h6 : μ∣(short P).coeff 6 := by
    have hu := h.early 6 le_rfl
    rw [he,coeff_C_mul,Nat.sub_self,pow_zero,mul_one] at hu
    rw [short,coeff_pack,if_pos (by decide),← hu]
    exact dvd_mul_right _ _
  have h7 : μ∣(short P).coeff 7 := by
    rw [short,coeff_pack,if_pos (by decide),h.late 7 (by decide) (by decide),he,coeff_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu : (short P).natDegree≤7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi;rw [short,coeff_pack,if_neg (by omega)]
  obtain ⟨u,hh⟩ := defect_fifth hd ht (h.quadratic hd ht hn) hu h6 h7 h11
  rw [short,coeff_pack,if_pos (by decide)] at hh
  have hx := h.early 5 (by decide)
  rw [he,coeff_C_mul,hh,mul_assoc] at hx
  refine ⟨u,hh,?_⟩
  rw [mul_left_cancel₀ hm hx,show 6-5=(1:ℕ) by decide,pow_one,mul_comm]

end MF01.LastGate.ContactLift.Ends.Twins
