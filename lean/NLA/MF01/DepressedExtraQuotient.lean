import NLA.MF01.DepressedExtraRead

/-! Positions 9 through 12 of P vanish, so the strict positive part
    of the quotient can be read directly from S². -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F] [CharP F 13]
  {T Y A G P S B L E : F[X]} {θ lam : F}

lemma read_L (h : Data T Y A G θ lam) (r : FullRows P S B L E)
    (hp : reflect 32 P=A*T+C θ*X^19) (hs : reflect 16 S=Y) :
    lPoly T S=L := by
  obtain ⟨k,hk⟩ := small_P h hp
  have h4 : X^4∣reflect 12 P := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_reflect,revAt_le (by omega),hk _ (by omega),if_neg (by omega)]
  have hd : X^4∣reflect 12 (S^2)*T^3-reflect 4 L := by
    obtain ⟨R,hr⟩ := h4
    obtain ⟨Q,hq⟩ := reciprocal h.u (approx_B h r hs)
    have he := congrArg (reflect 12) r.quotient
    rw [reflect_sub,reflect_add,reflect_mul _ _ r.degB r.degL,rev_pad 4 r.degE,hr] at he
    refine ⟨(R+reflect 8 E)*T^3+X^6*Q*reflect 4 L,?_⟩
    linear_combination T^3*he+reflect 4 L*hq
  have he : (reflect 4 L)%ₘX^4=reflect 4 L := by
    apply (modByMonic_eq_self_iff (monic_X.pow 4)).mpr
    rw [degree_X_pow,degree_lt_iff_coeff_zero]
    intro i hi
    by_cases hn : i=4
    · subst i
      rw [coeff_reflect,revAt_le (by decide : 4≤4)]
      exact r.zeroL
    exact coeff_eq_zero_of_natDegree_lt
      (natDegree_reflect_le.trans_lt (max_lt (by omega) (r.degL.trans_lt (by omega))))
  rw [lPoly,modByMonic_eq_of_dvd_sub (monic_X.pow 4) hd,he,reflect_reflect]

end MF01.LastGate.Depressed.Extra
