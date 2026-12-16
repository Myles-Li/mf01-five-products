import NLA.MF01.DepressedZeroSparse

/-! The additional row at index 20 follows by improving the truncated
    square root by one order, using G(0)=0 and the centered input. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero
variable {F : Type*} [Field F] [CharP F 13] {T Y A G : F[X]} {θ lam p d : F}

lemma root21 (hf : ContactFlow T Y (pair p d) (C θ+G*X))
    (hn : T.coeff 1=0) (hg : G.coeff 0=0) :
    X^21∣Y-approxS T (d-2*p) θ := by
  let B := T^7*(1-C (halfLift T (d-2*p))*X^13)
  have hB : X^2∣B-1 := by
    have ht : X^2∣T-1 := by
      rw [X_pow_dvd_iff]
      intro i hi
      interval_cases i <;> norm_num [coeff_one,hf.u,hn]
    have ht7 := sub_dvd_pow_sub_pow T 1 7
    rw [one_pow] at ht7
    obtain ⟨R,hr⟩ := ht.trans ht7
    refine ⟨R-T^7*C (halfLift T (d-2*p))*X^11,?_⟩
    unfold B
    linear_combination hr
  obtain ⟨R,hr⟩ := hB
  obtain ⟨V,hv⟩ := X_dvd_iff.mpr hg
  obtain ⟨Q,hq⟩ := sq13 hf.u (d-2*p)
  change B^2-_=X^26*Q at hq
  apply unique_rev hf.w (approx_const hf.u _ _)
  refine ⟨(C (p^13*(p-d)^13)*T-Q)*X^5+V-2*R*C (θ/2)-C (θ/2)^2*X^17,?_⟩
  rw [hf.sqr,pair_expansion,hv,← dbl_C θ]
  change _-(B+C (θ/2)*X^19)^2=_
  linear_combination -hq-2*X^19*C (θ/2)*hr

lemma row20 (h : Data T Y A G θ lam) (hg : G.coeff 0=0) :
    (T^7).coeff 20=lam*(T^7).coeff 7 := by
  obtain ⟨p,d,rfl,rfl⟩ := h.ends
  have hr := coeff_dvd_sub (root21 h.flow h.next hg) (by decide : 20<21)
  rw [coeff_eq_zero_of_natDegree_lt (h.flow.deg.trans_lt (by decide : 16<20)),
    approxS,half_eq h.next,mul_sub,mul_one,← mul_assoc,mul_comm (T^7),
    coeff_add,coeff_sub,coeff_mul_X_pow',coeff_C_mul,coeff_C_mul_X_pow,
    if_pos (by decide : 13≤20),if_neg (by decide : 20≠19),add_zero] at hr
  exact sub_eq_zero.mp hr.symm

end MF01.LastGate.Depressed.Zero
