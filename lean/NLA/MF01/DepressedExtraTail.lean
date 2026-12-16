import NLA.MF01.DepressedEntry

/-! Improve the truncated square root by one degree with an arbitrary
    constant coefficient of G. Neither θ nor g is required to be nonzero. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13] {T Y A G : F[X]} {θ lam p d g : F}

lemma Extra.root21 (hf : ContactFlow T Y (pair p d) (C θ+G*X))
    (hn : T.coeff 1=0) (hg : G.coeff 0=g) :
    X^21∣Y-(approxS T (d-2*p) θ+C (g/2)*X^20) := by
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
  obtain ⟨V,hv⟩ : X∣G-C g := by rw [X_dvd_iff,coeff_sub,coeff_C_zero,hg,sub_self]
  obtain ⟨Q,hq⟩ := sq13 hf.u (d-2*p)
  change B^2-_=X^26*Q at hq
  apply unique_rev hf.w
  · rw [coeff_add,approx_const hf.u,coeff_C_mul_X_pow,if_neg (by decide),add_zero]
  let L := C (θ/2)+C (g/2)*X
  refine ⟨(C (p^13*(p-d)^13)*T-Q)*X^5+V-2*R*L-L^2*X^17,?_⟩
  rw [hf.sqr,pair_expansion,sub_eq_iff_eq_add.mp hv,← dbl_C θ,← dbl_C g]
  change _-(B+C (θ/2)*X^19+C (g/2)*X^20)^2=_
  unfold L
  linear_combination -hq-2*X^19*(C (θ/2)+C (g/2)*X)*hr

theorem Data.c20 (h : Data T Y A G θ lam) :
    (T^7).coeff 20=lam*(T^7).coeff 7-G.coeff 0/2 := by
  obtain ⟨p,d,rfl,rfl⟩ := h.ends
  have hr := coeff_dvd_sub (Extra.root21 h.flow h.next rfl) (by decide : 20<21)
  rw [coeff_eq_zero_of_natDegree_lt (h.flow.deg.trans_lt (by decide : 16<20)),
    coeff_add,coeff_C_mul_X_pow,if_pos rfl,approxS,half_eq h.next,mul_sub,mul_one,
    ← mul_assoc,mul_comm (T^7),coeff_add,coeff_sub,coeff_mul_X_pow',coeff_C_mul,
    coeff_C_mul_X_pow,if_pos (by decide : 13≤20),if_neg (by decide : 20≠19),
    add_zero,show 20-13=7 by decide] at hr
  linear_combination -hr

end MF01.LastGate.Depressed
