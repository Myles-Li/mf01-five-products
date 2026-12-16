import NLA.MF01.TwinsFollow

/-! Normalize the deviations at a common scale before passing to
the tangent equations. This avoids using a section of the residue map. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


structure Change (a t : V) (P U p q : V[X]) : Prop where
  live : t≠0
  small : π t=0
  octic : P-baseP a=C t*p
  quartic : U-baseU a=C t*q

variable {P U p q : V[X]} {a t u : V}

lemma Change.bounds (h : Change a t P U p q)
    (hP : P.natDegree≤8) (hP' : P.coeff 8=1) (hU : U.natDegree≤4) (hU' : U.coeff 4=1) :
    (p.map π).natDegree≤7 ∧ (q.map π).natDegree≤3 := by
  have hp := trim (n:=7) ((natDegree_sub_le P (baseP a)).trans (max_le hP (baseP_bound a).1))
    (by rw [coeff_sub,hP',(baseP_bound a).2,sub_self])
  have hq := trim (n:=3) ((natDegree_sub_le U (baseU a)).trans (max_le hU (baseU_bound a).1))
    (by rw [coeff_sub,hU',(baseU_bound a).2,sub_self])
  rw [h.octic,natDegree_C_mul h.live] at hp
  rw [h.quartic,natDegree_C_mul h.live] at hq
  exact ⟨natDegree_map_le.trans hp,natDegree_map_le.trans hq⟩

lemma Change.readP (h : Change a t P U p q) (i : ℕ)
    (he : (P^2-baseP a^2).coeff i=t*u) :
    pRow (π a) (p.map π) i=π u := by
  have hx := congrArg (Polynomial.map π) h.octic
  rw [Polynomial.map_sub,map_baseP,Polynomial.map_mul,Polynomial.map_C,
    h.small,map_zero,zero_mul,sub_eq_zero] at hx
  have hh : P^2-baseP a^2=C t*((P+baseP a)*p) := by
    linear_combination (P+baseP a)*h.octic
  rw [hh,coeff_C_mul] at he
  rw [← mul_left_cancel₀ h.live he,← coeff_map,Polynomial.map_mul,Polynomial.map_add,hx,
    map_baseP,add_mul,coeff_add,pRow,two_mul]

lemma Change.readU (h : Change a t P U p q) (i : ℕ)
    (he : (U^2-P-(baseU a^2-baseP a)).coeff i=t*u) :
    qRow (π a) (p.map π) (q.map π) i=π u := by
  have hx := congrArg (Polynomial.map π) h.quartic
  rw [Polynomial.map_sub,map_baseU,Polynomial.map_mul,Polynomial.map_C,
    h.small,map_zero,zero_mul,sub_eq_zero] at hx
  have hh : U^2-P-(baseU a^2-baseP a)=C t*((U+baseU a)*q-p) := by
    linear_combination (U+baseU a)*h.quartic-h.octic
  rw [hh,coeff_C_mul] at he
  rw [← mul_left_cancel₀ h.live he,← coeff_map,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_add,hx,map_baseU,add_mul,coeff_sub,coeff_add,qRow,two_mul]

end MF01.LastGate.ContactLift.Ends.Twins
