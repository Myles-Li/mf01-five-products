import NLA.MF01.TwinsSixLow

/-! After dividing the actual block error by t squared, retain the
terms of weight one. The right fifth coefficient supplies the X^5 term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P T M U N : V[X]} {t a b η y u v d : V} {x : ResidueField V}

lemma Compare.four_low {k : ℕ} (h : Compare t 16 6 k (P^2) T) (he : T=C (t^2)*M)
    (i : ℕ) (hi : i≤4) : M.coeff i=(P^2).coeff i*t^(4-i) := by
  have hh := h.early i (by omega)
  rw [he,coeff_C_mul,show 6-i=2+(4-i) by omega,pow_add,mul_left_comm ((P^2).coeff i)] at hh
  exact mul_left_cancel₀ (pow_ne_zero 2 h.live) hh

lemma Signal.low (s : Signal t P x a b U N u v y d η) (i : ℕ) (hi : i<14) :
    (P^2).coeff i=U.coeff i := by
  rw [s.exact_sq,coeff_add,
    X_pow_dvd_iff.mp (dvd_mul_right (X^14) (quadBase a b)) i hi,zero_add]

lemma Compare.through_five (h : Compare t 16 6 14 (P^2) T)
    (he : T=C (t^2)*M) (s : Signal t P x a b U N u v y d η)
    (h3 : ((P.map π)^2).coeff 3=x^13) :
    ∃ A : V[X], X^6∣M-C t*A ∧ A.map π=C (x^13)*(X^3+X^5) := by
  obtain ⟨R,hR,hr,hd⟩ := cut (n:=3) (P:=M) h.small (P^2).coeff
    (fun i hi => h.four_low he i (by omega))
  have h4 := h.four_low he 4 le_rfl
  rw [s.low 4 (by decide),s.fourth,Nat.sub_self,pow_zero,mul_one] at h4
  have h5 : M.coeff 5=t*y := by
    have hh := h.early 5 (by decide)
    rw [he,coeff_C_mul,s.low 5 (by decide),s.fifth,show 6-5=(1:ℕ) by decide,pow_one] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 h.live)
    linear_combination hh
  refine ⟨R+C (t*d)*X^4+C y*X^5,?_,?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hl : i<4
    · rw [if_neg hl.ne,if_neg (by omega),add_zero,add_zero]
      simpa only [coeff_sub,coeff_C_mul] using X_pow_dvd_iff.mp hR i hl
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 3 < i))]
    interval_cases i <;> norm_num [h4,h5]
    ring
  rw [← coeff_map,Polynomial.map_pow,h3] at hr
  rw [Polynomial.map_add,Polynomial.map_add,hr,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,map_mul,h.small,zero_mul,s.lead5,map_zero,zero_mul,
    add_zero,Polynomial.map_pow,Polynomial.map_X]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
