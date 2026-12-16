import NLA.MF01.DepressedExtraTail

/-! Explicit finite reads for S, B, L and the low entries of E.
    The input A is used only to identify the single removable direction. -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F]

noncomputable def sPoly (U : F[X]) (lam : F) :=
  reflect 16 ((U^7*(1-C lam*X^13)) %ₘ X^17)
noncomputable def bPoly (U : F[X]) :=
  reflect 8 (U^10 %ₘ X^9)
noncomputable def lPoly (U S : F[X]) :=
  reflect 4 ((reflect 12 (S^2)*U^3) %ₘ X^4)

variable [CharP F 13] {T Y A G P S B L E : F[X]} {θ lam : F}
variable (h : Data T Y A G θ lam)
include h

lemma small_P (hp : reflect 32 P=A*T+C θ*X^19) :
    ∃ k : F, ∀ i : ℕ, i≤12 → P.coeff i=if i≤6 then k*T.coeff (6-i) else 0 := by
  obtain ⟨p,d,hA,-⟩ := h.ends
  refine ⟨p^13*(p-d)^13,?_⟩
  intro i hi
  have ht := h.deg
  have he := congrArg (fun f : F[X] => f.coeff (32-i)) hp
  rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self (by omega),hA,pair_expansion,
    add_mul,sub_mul,one_mul,mul_right_comm _ (X^13) T,mul_right_comm _ (X^26) T,
    coeff_add,coeff_add,coeff_sub,coeff_C_mul_X_pow,
    coeff_mul_X_pow',coeff_mul_X_pow',coeff_C_mul,coeff_C_mul] at he
  rw [if_neg (by omega : 32-i≠19),if_pos (by omega : 13≤32-i),
    coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree<32-i),
    coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree<32-i-13),
    mul_zero,sub_zero,zero_add,add_zero,show 32-i-26=6-i by omega] at he
  simpa only [show 26≤32-i ↔ i≤6 by omega] using he

lemma read_S (hs : reflect 16 S=Y) : sPoly T lam=S := by
  obtain ⟨p,d,rfl,rfl⟩ := h.ends
  have hd : X^17∣Y-T^7*(1-C (half p d)*X^13) := by
    obtain ⟨Q,hq⟩ := rootS h.flow
    rw [approxS,half_eq h.next] at hq
    refine ⟨X^3*Q+C (θ/2)*X^2,?_⟩
    linear_combination hq
  have he : Y%ₘX^17=Y := by
    apply (modByMonic_eq_self_iff (monic_X.pow 17)).mpr
    exact degree_lt_degree (by rw [natDegree_X_pow];exact h.flow.deg.trans_lt (by decide))
  rw [sPoly,← modByMonic_eq_of_dvd_sub (monic_X.pow 17) hd,he,← hs,reflect_reflect]

variable (r : FullRows P S B L E) (hs : reflect 16 S=Y)
include r hs

lemma approx_B : X^10∣reflect 8 B-T^10 := by
  obtain ⟨p,d,rfl,rfl⟩ := h.ends
  apply rootB h.flow
  · rw [coeff_reflect,revAt_le (by decide : 0≤8)]
    exact r.topB
  rw [← hs]
  exact rev_sq r.degB (by decide : 10≤8+8) r.degJ

lemma read_B : bPoly T=B := by
  have hd := (pow_dvd_pow _ (by decide : 9≤10)).trans (approx_B h r hs)
  have he : (reflect 8 B)%ₘX^9=reflect 8 B := by
    apply (modByMonic_eq_self_iff (monic_X.pow 9)).mpr
    apply degree_lt_degree
    rw [natDegree_X_pow]
    exact natDegree_reflect_le.trans_lt (max_lt (by decide) (r.degB.trans_lt (by decide)))
  rw [bPoly,← modByMonic_eq_of_dvd_sub (monic_X.pow 9) hd,he,reflect_reflect]

lemma seven_B : B.coeff 7=0 := by
  have hd : X^2∣T-1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> norm_num [coeff_one,h.u,h.next]
  have ht := sub_dvd_pow_sub_pow T 1 10
  rw [one_pow] at ht
  have hr := coeff_dvd_sub (approx_B h r hs) (by decide : 1<10)
  rw [coeff_dvd_sub (hd.trans ht) (by decide : 1<2),coeff_one,if_neg (by decide),
    coeff_reflect,revAt_le (by decide : 1≤8)] at hr
  exact hr

end MF01.LastGate.Depressed.Extra
