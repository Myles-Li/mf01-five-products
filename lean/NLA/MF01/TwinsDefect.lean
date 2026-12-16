import NLA.MF01.TwinsEuler

/-! Because P is monic, the leading two error coefficients control
every row of the differential defect. This includes coefficient five
of the original error, with no factor of thirteen lost. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {P U : R[X]} {a b d : R}

lemma defect_scaled (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (he : P^2=X^14*quadBase a b+U) (hu : U.natDegree≤7)
    (h6 : d∣U.coeff 6) (h7 : d∣U.coeff 7) :
    ∀ i, d∣(defect a b U).coeff i := by
  have hh (n : ℕ) (hn : 6≤n) : d∣U.coeff n := by
    by_cases hv : 7<n
    · rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt hv)];exact dvd_zero _
    interval_cases n
    · exact h6
    exact h7
  obtain ⟨M,hM⟩ := defect_dvd he
  have hm : C d∣M := by
    apply high_dvd hd (by rw [ht];exact isUnit_one)
    intro i
    left
    rw [← hM,show 8+i=6+i+2 by omega,defect_row]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hh _ (by omega)) _)
      (dvd_mul_of_dvd_right (hh _ (by omega)) _)) (dvd_mul_of_dvd_right (hh _ (by omega)) _)
  rw [← C_dvd_iff_dvd_coeff,hM]
  exact dvd_mul_of_dvd_right hm _

lemma defect_fifth (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (he : P^2=X^14*quadBase a b+U) (hu : U.natDegree≤7)
    (h6 : d∣U.coeff 6) (h7 : d∣U.coeff 7) (h11 : IsUnit (11:R)) : d∣U.coeff 5 := by
  have hh := defect_scaled hd ht he hu h6 h7 7
  obtain ⟨x,hx⟩ := h6
  obtain ⟨y,hy⟩ := h7
  obtain ⟨z,hz⟩ := hh
  obtain ⟨v,hv⟩ := h11.exists_right_inv
  rw [defect_row a b U 5] at hz
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at hz
  refine ⟨-(z+9*a*x+7*b*y)*v,?_⟩
  linear_combination -v*hz-9*a*v*hx-7*b*v*hy-U.coeff 5*hv

end MF01.LastGate.ContactLift.Ends.Twins
