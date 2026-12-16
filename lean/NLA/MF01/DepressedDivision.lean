import NLA.MF01.DepressedRoot

/-! Read the second root and the quotient directly from translated rows.
    All identities here use arbitrary field elements for the endpoint pair. -/
open Polynomial
namespace MF01.LastGate.Depressed

variable {F : Type*} [Field F] [CharP F 13]
variable {T R S B D J : F[X]} {p d θ : F}

lemma reciprocal (hu : T.coeff 0=1) (hr : X^10∣J-T^10) : X^10∣J*T^3-1 := by
  obtain ⟨Q,hq⟩ := hr
  obtain ⟨V,hv⟩ := frob_start hu
  refine ⟨Q*T^3+C ((T.coeff 1)^13)*X^3+X^16*V,?_⟩
  linear_combination T^3*hq+hv

omit [CharP F 13] in
lemma quotient_zero (r : FullRows R S B D J)
    (hr : X^10∣reflect 8 B*T^3-1) : (reflect 12 (S^2-R)*T^3).coeff 5=0 := by
  have hd : X^10∣reflect 12 (S^2-R)*T^3-
      (reflect 4 D+reflect 8 J*T^3*X^4) := by
    rw [r.quotient,reflect_add,reflect_mul _ _ r.degB r.degL,rev_pad 4 r.degE]
    obtain ⟨Q,hq⟩ := hr
    refine ⟨Q*reflect 4 D,?_⟩
    linear_combination reflect 4 D*hq
  have hz : (reflect 4 D).natDegree<5 :=
    natDegree_reflect_le.trans_lt (max_lt (by decide) (r.degL.trans_lt (by decide)))
  have hb := coeff_dvd_sub hr (by decide : 1<10)
  rw [next_product,coeff_reflect,coeff_reflect,revAt_le (by decide : 0≤8),
    revAt_le (by decide : 1≤8),coeff_one,if_neg (by decide)] at hb
  change B.coeff 8*(T^3).coeff 1+B.coeff 7*(T^3).coeff 0=0 at hb
  rw [r.topB,one_mul] at hb
  rw [coeff_dvd_sub hd (by decide : 5<10),coeff_add,coeff_eq_zero_of_natDegree_lt hz,
    show 5=1+4 by decide,coeff_mul_X_pow,next_product,coeff_reflect,coeff_reflect,
    revAt_le (by decide : 0≤8),revAt_le (by decide : 1≤8),zero_add]
  change J.coeff 8*(T^3).coeff 1+J.coeff 7*(T^3).coeff 0=0
  rw [r.skewE]
  linear_combination J.coeff 8*hb

lemma read_rows (r : FullRows R S B D J)
    (h : ContactFlow T (reflect 16 S) (pair p d) (C θ+reflect 12 (S^2-R)*X)) :
    (T^10).coeff 9=0 ∧ (reflect 12 (S^2-R)*T^3).coeff 5=0 := by
  have hb : (reflect 8 B).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤8)]
    exact r.topB
  have h2 : X^10∣(reflect 8 B)^2-reflect 16 S :=
    rev_sq r.degB (by decide : 10≤8+8) r.degJ
  have he := rootB h hb h2
  have hd := natDegree_reflect_le.trans (max_le (le_refl 8) r.degB)
  exact ⟨ninth hd he,quotient_zero r (reciprocal h.u he)⟩

end MF01.LastGate.Depressed
