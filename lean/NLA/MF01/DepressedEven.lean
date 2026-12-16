import NLA.MF01.DepressedOdd

/-! For an even input the two odd tail rows force the endpoint
    parameter to vanish unless the input is constant. -/
open Polynomial
namespace MF01.LastGate.Depressed.Series
variable {F : Type*} [Field F] {T Y A G : F[X]} {p d lam : F}

lemma even_input (h : Data T Y A G 0 lam) (hc : T.coeff 3=0) (he : T.coeff 5=0) :
    T=expand F 2 (1+C (T.coeff 2)*X+C (T.coeff 4)*X^2+C (T.coeff 6)*X^3) := by
  rw [map_add,map_add,map_add,map_one,map_mul,map_mul,map_mul,expand_C,
    expand_C,expand_C,map_pow,map_pow,expand_X,← pow_mul,← pow_mul]
  ext i
  rw [coeff_add,coeff_add,coeff_add,coeff_one,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow]
  by_cases hi : i≤6
  · interval_cases i <;> norm_num [h.u,h.next,hc,he]
  rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega : 6 < i)),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  ring

lemma even_tail (h : Data T Y A G 0 lam) (hc : T.coeff 3=0) (he : T.coeff 5=0)
    (hn : lam≠0) : (T^7).coeff 4=0 ∧ (T^7).coeff 6=0 := by
  have hw : (T^7).coeff 17=0 ∧ (T^7).coeff 19=0 := by
    rw [even_input h hc he,← map_pow (expand F 2),
      coeff_expand (by decide : 0<2),coeff_expand (by decide : 0<2)]
    norm_num
  have h4 := h.c17
  have h6 := h.c19
  rw [hw.1] at h4
  rw [hw.2,zero_div,sub_zero] at h6
  exact ⟨(mul_eq_zero.mp h4.symm).resolve_left hn,(mul_eq_zero.mp h6.symm).resolve_left hn⟩

variable [CharP F 13]

lemma even_constant (h : Data T Y A G 0 lam) (hc : T.coeff 3=0) (he : T.coeff 5=0)
    (hf : T.coeff 6= -4*T.coeff 2*T.coeff 4-2*(T.coeff 3)^2-2*(T.coeff 2)^3)
    (hn : lam≠0) : T=1 := by
  obtain ⟨h4,h6⟩ := even_tail h hc he hn
  obtain ⟨h0,h1,hs⟩ := square_terms h
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  have hd := hs 4 (by decide)
  have hz := hs 6 (by decide)
  rw [recurrence h0 1] at h2
  rw [recurrence h0 2] at h3
  rw [recurrence h0 3] at hd
  rw [recurrence h0 5] at hz
  norm_num [Finset.sum_range_succ,h1,h4,h6,hc] at h2 h3 hd hz
  have hy := h3.resolve_left two_unit13
  rw [hy,zero_mul] at hz
  have hb4 : 4*T.coeff 4=(T.coeff 2)^2 := by
    rw [←hd,←h2];ring
  have hb : T.coeff 2=0 := by
    apply eq_zero_of_pow_eq_zero (n:=3)
    have hu : (3:F)≠0 := by
      exact_mod_cast (show ((3:ℕ):F)≠0 from fun e =>
        (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff F 13 _).mp e))
    apply mul_left_cancel₀ hu
    rw [← hz,hc] at hf
    linear_combination hf-T.coeff 2*hb4
  have hd0 : T.coeff 4=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (two_unit13 (F:=F)))
    rw [hb] at hb4
    linear_combination hb4
  rw [even_input h hc he,hb,hd0,←hz]
  simp

end MF01.LastGate.Depressed.Series
