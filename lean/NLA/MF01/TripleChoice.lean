import NLA.MF01.TripleTest

/-! The local dichotomy. The low terms of the scaled error of
the fourth root must vanish unless the leading remainder cancels. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal}
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

lemma Chart.step_bound (z : Chart r) {m : ℕ} (hb : z.t^(10-m)∣f.b) :
    (z.step.map π).natDegree≤m := by
  obtain ⟨w,hw⟩ := hb
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_map]
  by_cases h4 : 4 < i
  · rw [coeff_eq_zero_of_natDegree_lt (z.step_degree.trans_le h4),map_zero]
  have he := z.read_step i
  rw [hw,show 10-m=(10-i)+(i-m) by omega,pow_add] at he
  have ha : z.step.coeff i=z.t^(i-m)*w*atOne r.D i := by
    apply mul_right_cancel₀ (pow_ne_zero (10-i) z.live)
    linear_combination -he
  rw [ha,map_mul,map_mul,map_pow,z.small,zero_pow (by omega : i-m≠0),zero_mul,zero_mul]

variable [CharP (ResidueField V) 13]

lemma Roots.read_I (r : Roots g) (hu : π f.u=0) :
    (f.I.map π).eval 1=π (atOne r.T 5) := by
  obtain ⟨N,hN⟩ := r.five.mpr hu
  have hf : f.F.map π=0 := by
    rw [Frame.F,rem8,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,← coeff_map]
    change rem8 c.reduce.B (f.E.map π)=0
    rw [f.rem,hu,map_zero,zero_mul]
  have hh := (pow_dvd_pow _ (by decide : 6≤10)).trans r.high
  rw [hu,map_zero,add_zero,hN,f.divide,Polynomial.map_add,Polynomial.map_mul,hf,
    add_zero,f.octic,show X^3*(X-1)^5*f.I.map π-X^12*((X-1)^5*N)=
      (X-1)^5*(X^3*f.I.map π-X^12*N) by ring,
    show (6:ℕ)=5+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 5 one_ne_X),
    ← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot,
    eval_sub,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,one_pow,one_pow,one_mul,one_mul,
    sub_eq_zero] at hh
  rw [hh,atOne,← coeff_map,map_taylor,map_one,hN,taylor_mul,taylor_pow,map_sub,taylor_X,
    taylor_one,map_one,add_sub_cancel_right,coeff_X_pow_mul _ 5 0,coeff_zero_eq_eval_zero]
  simp [taylor_apply,eval_comp]

lemma Layer.leading (h : Layer z) (hj : (X-1)^2∣f.J.map π) :
    (h.W.map π).coeff 4=(z.Q.map π).coeff 4*(h.W.map π).coeff 5 := by
  have hu := f.direction.resolve_right (fun hl => hl.2 hj)
  have ht := h.test hj
  rw [target,eval_sub,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,one_pow,one_pow,
    one_mul,one_mul,eval_C,eval_C,r.read_I hu,sub_eq_zero] at ht
  rw [coeff_map,coeff_map,coeff_map,h.high 5 le_rfl (by decide),Nat.sub_self,pow_zero,
    mul_one,map_mul,← mul_assoc]
  exact ht

theorem Layer.choice (h : Layer z) :
    (z.step.map π).natDegree≤3 ∧
      ((h.W.map π).coeff 4=(z.Q.map π).coeff 4*(h.W.map π).coeff 5 ∨
        (z.step.map π).natDegree≤1) := by
  refine ⟨z.step_bound z.seven,?_⟩
  by_cases hj : (X-1)^2∣f.J.map π
  · exact .inl (h.leading hj)
  exact .inr (z.step_bound (z.nine hj))

end MF01.LastGate.ContactLift.Ends.Triple
