import NLA.MF01.DepressedFlow

/-! The term in X^26 from the two endpoint factors is invisible to both
    truncated roots. Centering removes the linear term of the first input. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13]
variable {T Y H : F[X]} {p d θ : F}
  (h : ContactFlow T Y (pair p d) (C θ+H*X))
include h

lemma rootS : X^20∣Y-approxS T (d-2*p) θ := by
  apply unique_rev h.w (approx_const h.u _ _)
  obtain ⟨Q,hq⟩ := sq20 h.u (d-2*p) θ
  refine ⟨H+C (p^13*(p-d)^13)*T*X^6-Q,?_⟩
  rw [h.sqr,pair_expansion]
  linear_combination -hq

lemma small : X^13∣Y-T^7 := by
  obtain ⟨Q,hq⟩ := rootS h
  refine ⟨X^7*Q-T^7*C (halfLift T (d-2*p))+C (θ/2)*X^6,?_⟩
  unfold approxS at hq
  linear_combination hq

lemma tail (hn : T.coeff 1=0) {i : ℕ} (hl : 16 < i) (hi : i<20) :
    (T^7).coeff i-half p d*(T^7).coeff (i-13)+(if i=19 then θ/2 else 0)=0 := by
  have he := coeff_dvd_sub (rootS h) hi
  rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hl),approxS,half_eq hn,
    mul_sub,mul_one,← mul_assoc,mul_comm (T^7),coeff_add,coeff_sub,coeff_mul_X_pow',
    coeff_C_mul,coeff_C_mul_X_pow,if_pos (by omega : 13 ≤ i)] at he
  exact he.symm

theorem tail_tests (hn : T.coeff 1=0) :
    (T^7).coeff 17=half p d*(T^7).coeff 4 ∧
    (T^7).coeff 18=half p d*(T^7).coeff 5 ∧
    (T^7).coeff 19=half p d*(T^7).coeff 6-θ/2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [if_neg (by decide : 17≠19),add_zero,sub_eq_zero]
      using tail h hn (i:=17) (by decide) (by decide)
  · simpa only [if_neg (by decide : 18≠19),add_zero,sub_eq_zero]
      using tail h hn (i:=18) (by decide) (by decide)
  have he := tail h hn (i:=19) (by decide) (by decide)
  rw [if_pos rfl,show 19-13=6 by decide] at he
  linear_combination he

variable {J : F[X]}

lemma rootB (hj : J.coeff 0=1) (hs : X^10∣J^2-Y) : X^10∣J-T^10 := by
  have h0 := h.u
  have ht : (T^10).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero] at h0 ⊢
    rw [eval_pow,h0,one_pow]
  apply unique_rev hj ht
  have hy := (pow_dvd_pow _ (by decide : 10≤20)).trans (rootS h)
  have hd : X^10∣J^2-approxS T (d-2*p) θ := by
    simpa only [sub_add_sub_cancel] using dvd_add hs hy
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd (tenth_sq h.u (d-2*p) θ)

omit h [CharP F 13] in
lemma ninth (hj : J.natDegree≤8) (hs : X^10∣J-T^10) : (T^10).coeff 9=0 := by
  have he := coeff_dvd_sub hs (by decide : 9<10)
  rw [coeff_eq_zero_of_natDegree_lt (hj.trans_lt (by decide : 8<9))] at he
  exact he.symm

end MF01.LastGate.Depressed
