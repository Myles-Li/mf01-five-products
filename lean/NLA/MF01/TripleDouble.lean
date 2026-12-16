import NLA.MF01.TripleForms

/-! Resonance and the two alternatives in the model force the
square direction to be a fourth power at the smaller scale. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13] {P Q W : F[X]} {d a b : F}

lemma no_leading (hs : Shape a b) (hW : W.natDegree≤5) (hw : 4≤W.natDegree)
    (h : X^13∣wr (X^8*quad a b) W) : W.coeff 4≠a*W.coeff 5 := by
  have hu : (quad a b).eval 0≠0 := by simpa [quad] using hs.constant
  obtain ⟨v,hv⟩ := one_term (x:=0) (s:=8) (d:=13) (A:=W) hu
    (by rw [map_zero,sub_zero];exact h) (by decide) (by decide) (by decide) le_rfl
  rw [map_zero,sub_zero] at hv
  change X^6∣W-C v*X^3*(quad a b)^2 at hv
  have hn : v≠0 := by
    intro h0
    rw [h0,map_zero,zero_mul,zero_mul,sub_zero] at hv
    have hd := (natDegree_le_of_dvd hv (ne_zero_of_natDegree_gt (by omega : 0<W.natDegree))).trans hW
    rw [natDegree_X_pow] at hd;omega
  have h4 := X_pow_dvd_iff.mp hv 4 (by decide)
  have h5 := X_pow_dvd_iff.mp hv 5 (by decide)
  rw [coeff_sub,sub_eq_zero,mul_assoc,coeff_C_mul,coeff_X_pow_mul _ 3 1,
    sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (quad a b).coeff i*(quad a b).coeff j)] at h4
  rw [coeff_sub,sub_eq_zero,mul_assoc,coeff_C_mul,coeff_X_pow_mul _ 3 2,
    sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (quad a b).coeff i*(quad a b).coeff j)] at h5
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,quad,coeff_add,
    coeff_C,coeff_X_pow,coeff_X,coeff_C_mul] at h4 h5
  norm_num at h4 h5
  rw [h4,h5]
  intro he
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_unit13 hn) hs.lead) hs.distinct
  linear_combination he

lemma Model.double (h : Model P Q W d) (hx : X^8∣P) :
    ∃ a : F, a≠0 ∧ P=X^8*(X+C a)^2 ∧ Q=X^4*(X+C a) ∧ W.coeff 4≠Q.coeff 4*W.coeff 5 := by
  obtain ⟨hs,hb⟩ := h.forms hx
  have hw := h.differential
  rw [h.high hx] at hw
  have hu := no_leading hs h.maxW h.minW hw
  have he := hb (h.either.resolve_left hu)
  have hp : P=X^8*(X+C (Q.coeff 4))^2 := by
    rw [h.high hx,he,quad];simp only [map_add,map_mul,map_pow,map_ofNat,map_zero];ring
  refine ⟨Q.coeff 4,hs.lead,hp,?_,hu⟩
  have hm : ((X:F[X])^4*(X+C (Q.coeff 4))).Monic :=
    (monic_X.pow 4).mul (monic_X_add_C _)
  apply unique_part two_unit13 (monic_of_natDegree_le_of_coeff_eq_one 5 h.degQ.le h.topQ) h.degQ hm
  · rw [(monic_X.pow 4).natDegree_mul (monic_X_add_C _),natDegree_X_pow,natDegree_X_add_C]
  rw [mul_pow,← pow_mul,show (4:ℕ)*2=8 by decide,← hp]
  exact h.lower.trans_lt (by decide)

end MF01.LastGate.ContactLift.Ends.Triple
