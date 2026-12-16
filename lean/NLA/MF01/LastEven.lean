import NLA.MF01.LastSingularC

open Polynomial
namespace MF01.LastGate
namespace Depressed
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} (r : Core F a b)

/-- With equal endpoint values and nonzero leading gap the center
is exactly the midpoint, and the translated sextic is even. -/
theorem midpoint (hu : r.top.natDegree≤6) (ht : r.θ=0) (hg : r.gap.coeff 0≠0) :
    2*center r=r.d ∧ (M r).comp (-X)=M r ∧
    (U r).coeff 3=0 ∧ (U r).coeff 5=0 ∧
    (U r).coeff 6= -4*(U r).coeff 2*(U r).coeff 4-2*((U r).coeff 2)^3 := by
  have hd := data r hu
  rw [ht] at hd
  obtain ⟨hc,he,hl,hf⟩ := hd.even_case (by rwa [gap_const])
  have h2 : 2*center r=r.d := by
    rw [lam,half,div_eq_zero_iff] at hl
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hl.resolve_right two_unit13))).symm
  refine ⟨h2,?_,hc,he,hf⟩
  have h1 := hd.next
  rw [U,coeff_reflect,revAt_le (by decide : 1≤6),show 6-1=5 by decide] at h1
  rw [U,coeff_reflect,revAt_le (by decide : 3≤6),show 6-3=3 by decide] at hc
  rw [U,coeff_reflect,revAt_le (by decide : 5≤6),show 6-5=1 by decide] at he
  rw [as_sum_range_C_mul_X_pow' (M r) ((deg_M r hu).trans_lt (by decide : 6<7))]
  norm_num [Finset.sum_range_succ,he,hc,h1,add_comp,mul_comp,pow_comp]
  ring

omit [CharP F 13] in
lemma symm_triple {m : F[X]} (h : F) (hn : 2*h=1) (hm : m.Monic)
    (hd : m.natDegree≤6) (hs : m.comp (-X)=m) (hr : (X-C h)^3∣m) :
    m=((X+C h)*(X-C h))^3 := by
  have hl : (X-C (-h))^3∣m := by
    obtain ⟨t,ht⟩ := hr
    rw [← hs,ht,mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_neg,sub_neg_eq_add]
    refine ⟨-t.comp (-X),?_⟩
    ring
  have hc := isCoprime_X_sub_C_of_isUnit_sub
    (show IsUnit (h- -h) from isUnit_iff_ne_zero.mpr (by
      rw [sub_neg_eq_add,← two_mul,hn];exact one_ne_zero))
  have hh := hc.symm.pow.mul_dvd hl hr
  have hh' : (((X-C (-h))*(X-C h))^3)∣m := by rwa [mul_pow]
  have he : m=((X-C (-h))*(X-C h))^3 := by
    apply eq_of_monic_of_dvd_of_natDegree_le
      (((monic_X_sub_C (-h)).mul (monic_X_sub_C h)).pow 3) hm hh'
    rw [natDegree_pow,(monic_X_sub_C (-h)).natDegree_mul (monic_X_sub_C h),
      natDegree_X_sub_C,natDegree_X_sub_C]
    exact hd
  rwa [map_neg,sub_neg_eq_add] at he

theorem triple (hu : r.top.natDegree≤6) (ht : r.θ=0) (hg : r.gap.coeff 0≠0)
    (hd : r.d=1) (hb : 16≤b) :
    M r=((X+C (center r))*(X-C (center r)))^3 := by
  obtain ⟨hc,hs,_⟩ := midpoint r hu ht hg
  rw [hd] at hc
  have hm := start_U r hu
  rw [U,coeff_reflect,revAt_le (by decide : 0≤6)] at hm
  apply symm_triple _ hc (monic_of_natDegree_le_of_coeff_eq_one 6 (deg_M r hu) hm)
    (deg_M r hu) hs
  obtain ⟨-,-,hr⟩ := r.cases.resolve_right (by rintro ⟨hz,-⟩;exact one_ne_zero (hd.symm.trans hz))
  rw [ht,map_zero,zero_mul,add_zero,d_split r hu] at hr
  obtain ⟨Q,hq⟩ : (X-1)^3∣reflect 6 r.top :=
    coprime01.symm.pow.dvd_of_dvd_mul_left ((pow_dvd_pow _ (by omega : 3≤b-13)).trans hr)
  rw [M,hq,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,map_one]
  have he : X+C (center r)-1=X-C (center r) := by
    have h2 := congrArg (C : F →+* F[X]) hc
    rw [map_mul,map_ofNat,map_one] at h2
    linear_combination h2
  rw [he]
  exact dvd_mul_right _ _

end Depressed
end MF01.LastGate
