import NLA.MF01.TripleOnly
import NLA.MF01.TripleUnit

/-! Determine the physical error scale and the leading shifted
profile without choosing a fifth root. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

noncomputable def Chart.e (z : Chart r) := (z.Q.map π).coeff 0

namespace Layer
variable (h : Layer z)
include h

lemma only : Only (z.P.map π) (z.Q.map π) (h.W.map π) (π h.δ) :=
  h.model.only h.unit

lemma gap_eq : z.gap.map π=tail5 z.e := by
  rw [h.factor,Polynomial.map_mul,Polynomial.map_C]
  exact h.only.error

lemma step_eq : z.step.map π=C (3*z.e^2) := by
  have hQ : z.Q.map π=X^5+C z.e := h.only.fifth
  have hP : z.P.map π=tenth z.e := h.only.upper
  rw [Chart.step,Polynomial.map_sub,Polynomial.map_pow,hQ,hP,tenth_diff]

lemma before_ten : f.b∣z.t^10 := by
  have hn : z.e≠0 := h.only.nonzero
  have h3 : (3:ResidueField V)≠0 := by
    exact_mod_cast (show ((3:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣3)
      ((CharP.cast_eq_zero_iff _ 13 3).mp h))
  have hu : IsUnit (z.step.coeff 0) := by
    rw [← residue_ne_zero_iff_isUnit,← coeff_map,h.step_eq,coeff_C_zero]
    exact mul_ne_zero h3 (pow_ne_zero _ hn)
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨atOne r.D 0*v,?_⟩
  rw [← mul_assoc,z.read_step,mul_comm (z.step.coeff 0),mul_assoc,hv,mul_one]

lemma five :
    π (z.gap.coeff 5)=5*z.e^3 ∧ π (z.gap.coeff 5)≠0 := by
  have hn : z.e≠0 := h.only.nonzero
  have h5 : (5:ResidueField V)≠0 := by
    exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp h))
  have he : π (z.gap.coeff 5)=5*z.e^3 := by
    rw [← coeff_map,h.gap_eq,tail5,coeff_add,coeff_C_mul_X_pow,if_pos rfl,coeff_C,
      if_neg (by decide : (5:ℕ)≠0),add_zero]
    linear_combination -z.e^3*(Outer.thirteen (R:=ResidueField V))
  exact ⟨he,he.trans_ne (mul_ne_zero h5 (pow_ne_zero 3 hn))⟩

lemma exact_d : ∃ s, f.d=z.t^15*s ∧ π s≠0 := by
  obtain ⟨s,hs⟩ := z.fifteen
  have hh := z.read_gap 5
  rw [hs,mul_assoc,mul_comm (z.gap.coeff 5)] at hh
  have hx := mul_left_cancel₀ (pow_ne_zero 15 z.live) hh
  refine ⟨s,hs,?_⟩
  intro he
  exact h.five.2 (by rw [← hx,map_mul,he,zero_mul])

lemma value_zero : π f.u=0 := by
  obtain ⟨s,hs,hs0⟩ := h.exact_d
  apply r.five.mp
  apply Local.shift.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← map_one π,← map_taylor,coeff_map]
  have he := z.read_gap i
  rw [hs,mul_assoc,show 20-i=15+(5-i) by omega,pow_add,
    mul_left_comm (z.gap.coeff i)] at he
  have hm := congrArg π (mul_left_cancel₀ (pow_ne_zero 15 z.live) he)
  rw [map_mul,map_mul,map_pow,z.small,zero_pow (by omega : 5-i≠0),mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left hs0

lemma upper (s : V) (hs : f.d=z.t^15*s) :
    C (π s)*f.A.map π=C (z.e^3)*X^6*(X-1)^5*(X+4) := by
  obtain ⟨a,-,ha⟩ := f.delayed h.value_zero
  have ht : π (atOne r.T 5)=5*a := by
    have hq := (pow_dvd_pow _ (by decide : 6≤10)).trans r.high
    rw [ha,h.value_zero,map_zero,add_zero] at hq
    obtain ⟨N,hN⟩ := r.five.mpr h.value_zero
    rw [hN,show C a*X^6*(X-1)^5*(X+4)-X^12*((X-1)^5*N)=
      (X-1)^5*(C a*X^6*(X+4)-X^12*N) by ring] at hq
    rw [show (6:ℕ)=5+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 5 one_ne_X),
      ← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot,
      eval_sub,eval_mul,eval_mul,eval_mul,eval_add,eval_pow,eval_pow,eval_X,eval_C,eval_ofNat,
      one_pow,one_pow,mul_one,one_mul,sub_eq_zero] at hq
    rw [atOne,← coeff_map,map_taylor,map_one,hN,taylor_mul,taylor_pow,map_sub,taylor_X,
      taylor_one,map_one,add_sub_cancel_right,coeff_X_pow_mul _ 5 0,coeff_zero_eq_eval_zero]
    simp only [taylor_apply,eval_comp,eval_add,eval_X,eval_C,zero_add,← hq]
    ring
  have hh := z.read_gap 5
  rw [hs,mul_assoc,mul_comm (z.gap.coeff 5)] at hh
  have hx := congrArg π (mul_left_cancel₀ (pow_ne_zero 15 z.live) hh)
  rw [map_mul,ht,h.five.1] at hx
  have he : π s*a=z.e^3 := by
    have h5 : (5:ResidueField V)≠0 := by
      exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣5)
        ((CharP.cast_eq_zero_iff _ 13 5).mp h))
    apply mul_left_cancel₀ h5
    linear_combination hx
  rw [ha,← he,map_mul];ring

end Layer
end MF01.LastGate.ContactLift.Ends.Triple
