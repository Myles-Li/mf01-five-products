import NLA.MF01.TwinsCloseInput

/-! Recover the one combination of the local cubic and the
quartic trace that the middle column can see. No first correction
of the lower third coefficient occurs in this result. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U : V[X]} {t a : V}

structure LeftRows (t a : V) (P U : V[X]) : Prop where
  thirteen : t^2∣13
  fifth : ∃ u, (P^2).coeff 5=t*u ∧ π u=4*(π a)^12
  sixth : t^2∣(P^2).coeff 6
  seventh : t^2∣(P^2).coeff 7
  gap : ∀ i, 8 ≤ i → i<12 → (P^2).coeff i=0

lemma LeftRows.high (h : LeftRows t a P U) (i : ℕ) (hi : 6 ≤ i) (hj : i≤11) :
    t^2∣(P^2-baseP a^2).coeff i := by
  obtain ⟨_,_,h6,h7,h8,h9,h10,h11⟩ := baseP_rows a
  rw [coeff_sub]
  apply dvd_sub
  · by_cases he : 8 ≤ i
    · rw [h.gap _ he (by omega)];exact dvd_zero _
    interval_cases i
    · exact h.sixth
    exact h.seventh
  interval_cases i <;> simp only [h6,h7,h8,h9,h10,h11] <;> try exact dvd_zero _
  exact dvd_mul_of_dvd_left h.thirteen _

lemma LeftRows.all (h : LeftRows t a P U) (i : ℕ) (hi : 5 ≤ i) (hj : i≤11) :
    t∣(P^2-baseP a^2).coeff i := by
  by_cases he : i=5
  · obtain ⟨u,hu,_⟩ := h.fifth
    rw [he,coeff_sub,(baseP_rows a).2.1,sub_zero,hu];exact dvd_mul_right _ _
  exact (dvd_pow_self _ (by decide : 2≠0)).trans (h.high i (by omega) hj)

variable [CharP (ResidueField V) 13]

theorem CloseInput.extract (h : CloseInput a t P U) (l : LeftRows t a P U) :
    ∃ u v : V, U.coeff 3=t*u ∧ (P^2).coeff 3=4*a^13+t*v ∧
      π v-3*(π a)^12*π u=3*(π a)^14 ∧ π (U.coeff 2)=6*(π a)^2 := by
  obtain ⟨p,q,d⟩ := h.lift
  obtain ⟨hp,hq⟩ := d.bounds h.capP h.topP h.capU h.topU
  have hz : qRow (π a) (p.map π) (q.map π) 7=0 := by
    have he : (U^2-P-(baseU a^2-baseP a)).coeff 7=t*0 := by
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (h.step.trans_lt (by decide : 3<7)),
        (baseU_rows a).2.2.2.2,sub_zero,mul_zero]
    rw [d.readU _ he,map_zero]
  have hf : pRow (π a) (p.map π) 5=4*(π a)^12 := by
    obtain ⟨u,hu,hv⟩ := l.fifth
    rw [← hv];apply d.readP
    rw [coeff_sub,(baseP_rows a).2.1,sub_zero,hu]
  have hh (i : ℕ) (hi : 6 ≤ i) (hj : i≤11) : pRow (π a) (p.map π) i=0 := by
    obtain ⟨u,hu⟩ := l.high i hi hj
    rw [pow_two t,mul_assoc] at hu
    rw [d.readP _ hu,map_mul,h.small,zero_mul]
  let v := ((P+baseP a)*p).coeff 3
  have he : (P^2-baseP a^2).coeff 3=t*v := by
    have hv : P^2-baseP a^2=C t*((P+baseP a)*p) := by
      linear_combination (P+baseP a)*d.octic
    rw [hv,coeff_C_mul]
  have hx := tangent_target hq hp hz hf (hh 6 le_rfl (by decide))
    (hh 7 (by decide) (by decide)) (hh 8 (by decide) (by decide)) (hh 9 (by decide) (by decide))
  rw [d.readP _ he,coeff_map] at hx
  rw [coeff_sub,(baseP_rows a).1] at he
  refine ⟨q.coeff 3,v,?_,by linear_combination he,hx,?_⟩
  · have hu := congrArg (fun W : V[X] => W.coeff 3) d.quartic
    rw [coeff_sub,coeff_C_mul,show (baseU a).coeff 3=0 by norm_num [baseU,coeff_pack],sub_zero] at hu
    exact hu
  have hm := congrArg (Polynomial.map π) d.quartic
  rw [Polynomial.map_sub,map_baseU,Polynomial.map_mul,Polynomial.map_C,h.small,map_zero,
    zero_mul,sub_eq_zero] at hm
  rw [← coeff_map,hm]
  norm_num [baseU,coeff_pack]

end MF01.LastGate.ContactLift.Ends.Twins
