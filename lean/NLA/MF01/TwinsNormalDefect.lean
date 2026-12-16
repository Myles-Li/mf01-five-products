import NLA.MF01.TwinsRightLead

/-! Normalize the full differential defect. Above degree eight every
coefficient vanishes after normalization and specialization, so
monicity makes its quotient a constant in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U N : V[X]} {t a b u v : V}

lemma defect_top (ht : t≠0) (hu : U.natDegree≤7)
    (he : defect a b U=C (t^2)*N)
    (h6 : U.coeff 6=t^2*u) (h7 : U.coeff 7=t^2*v) (hv : π v=0) :
    (N.map π).natDegree≤8 ∧ (N.map π).coeff 8= -10*π u := by
  have hh (i : ℕ) := congrArg (fun K : V[X] => K.coeff (i+2)) he
  simp only [defect_row,coeff_C_mul] at hh
  have hz (n : ℕ) (hn : 7<n) := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hn)
  have hd : N.coeff 9= -9*v := by
    have h := hh 7
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at h
    rw [hz 8 (by decide),hz 9 (by decide),h7] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination -h
  have hx : N.coeff 8= -10*u-8*a*v := by
    have h := hh 6
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at h
    rw [hz 8 (by decide),h6,h7] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination -h
  refine ⟨?_,by rw [coeff_map,hx,map_sub,map_mul,map_mul,map_neg,map_ofNat,hv,mul_zero,sub_zero]⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_map]
  by_cases h9 : i=9
  · rw [h9,hd,map_mul,hv,mul_zero]
  have h := hh (i-2)
  rw [hz _ (by omega : 7 < i-2),hz _ (by omega : 7 < i-2+1),hz _ (by omega : 7 < i-2+2),
    Nat.sub_add_cancel (by omega : 2 ≤ i),mul_zero,mul_zero,mul_zero,
    zero_add,zero_add] at h
  rw [(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ht),map_zero]

lemma normalized_defect (ht : t≠0) (hp : P.natDegree≤8) (hp' : P.coeff 8=1)
    (he : P^2=X^14*quadBase a b+U) (hu : U.natDegree≤7)
    (h6 : U.coeff 6=t^2*u) (h7 : U.coeff 7=t^2*v) (hv : π v=0) :
    ∃ N : V[X], defect a b U=C (t^2)*N ∧ N.map π=P.map π*C (-10*π u) := by
  have hd := defect_scaled hp hp' he hu (show t^2∣U.coeff 6 from ⟨_,h6⟩) ⟨_,h7⟩
  rw [← C_dvd_iff_dvd_coeff] at hd
  obtain ⟨N,hN⟩ := hd
  have hm := monic_of_natDegree_le_of_coeff_eq_one 8 hp hp'
  have hn := natDegree_eq_of_le_of_coeff_ne_zero hp (hp'.trans_ne one_ne_zero)
  have hs := defect_dvd he
  rw [hN] at hs
  have hh := Polynomial.map_dvd π (cancel_scalar (pow_ne_zero _ ht) hm hs)
  obtain ⟨hc,htop⟩ := defect_top ht hu hN h6 h7 hv
  refine ⟨N,hN,?_⟩
  exact (proportional (hm.map π) ((hm.natDegree_map π).trans hn) hc hh).trans (by rw [htop])

end MF01.LastGate.ContactLift.Ends.Twins
