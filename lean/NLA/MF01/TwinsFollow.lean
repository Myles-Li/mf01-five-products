import NLA.MF01.TwinsRank

/-! The reference quartic follows the octic at any scale dividing
t. The high residual rows of its square are multiples of thirteen. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U : V[X]} {t a η : V}

lemma map_baseP (a : V) : (baseP a).map π=baseP (π a) := by
  ext i
  rw [coeff_map]
  by_cases hi : 8 < i
  · rw [coeff_eq_zero_of_natDegree_lt ((baseP_bound _).1.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((baseP_bound _).1.trans_lt hi),map_zero]
  interval_cases i <;> simp [baseP,coeff_pack,map_ofNat]

lemma map_baseU (a : V) : (baseU a).map π=baseU (π a) := by
  ext i
  rw [coeff_map]
  by_cases hi : 4 < i
  · rw [coeff_eq_zero_of_natDegree_lt ((baseU_bound _).1.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((baseU_bound _).1.trans_lt hi),map_zero]
  interval_cases i <;> simp [baseU,coeff_pack,map_ofNat]

lemma baseU_high (a : V) (i : ℕ) (hi : 4 ≤ i) : (13:V)∣(baseU a^2-baseP a).coeff i := by
  obtain ⟨hu,ht⟩ := baseU_bound a
  obtain ⟨hp,hp'⟩ := baseP_bound a
  by_cases hb : 8 < i
  · have hh : (baseU a^2-baseP a).natDegree≤8 :=
      (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_pow];omega) hp)
    rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt hb)]
    exact dvd_zero _
  obtain ⟨_,h4,h5,h6,h7⟩ := baseU_rows a
  interval_cases i
  · rw [h4,show (39:V)=13*3 by norm_num,mul_assoc];exact dvd_mul_right _ _
  · rw [h5];exact dvd_zero _
  · rw [h6];exact dvd_mul_right _ _
  · rw [h7];exact dvd_zero _
  rw [coeff_sub,sq,(leading_pair hu hu).1,ht,hp',one_mul,sub_self];exact dvd_zero _

lemma follow_root [CharP (ResidueField V) 13] {d : V}
    (hd : U.natDegree≤4) (ht : U.coeff 4=1) (hs : (U^2-P).natDegree≤3)
    (hh : d∣13) (he : C d∣P-baseP a) : C d∣U-baseU a := by
  obtain ⟨hu,hu'⟩ := baseU_bound a
  apply high_dvd (n:=4) (A:=U+baseU a) ((natDegree_add_le _ _).trans (max_le hd hu))
  · rw [coeff_add,ht,hu',one_add_one_eq_two];exact unit_two V (by decide : 2<13)
  intro i
  left
  rw [C_dvd_iff_dvd_coeff] at he
  have hp := he (4+i)
  have hz := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by omega : 3 < 4+i))
  rw [show (U+baseU a)*(U-baseU a)=(U^2-P)+(P-baseP a)-(baseU a^2-baseP a) by ring,
    coeff_sub,coeff_add,hz,zero_add]
  exact dvd_sub hp (hh.trans (baseU_high _ _ (by omega)))

end MF01.LastGate.ContactLift.Ends.Twins
