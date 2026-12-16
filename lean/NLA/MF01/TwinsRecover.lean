import NLA.MF01.TwinsProfiles

/-! Recover all coefficients in the two normalized high and low
remainders from their endpoint congruences. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] {A B T : F[X]} {u : F}

lemma inverse_ten {R : Type*} [CommRing R] (z : R) :
    z^2∣1-(1+z)^10*(1-10*z) := by
  refine ⟨55+330*z+990*z^2+1848*z^3+2310*z^4+1980*z^5+1155*z^6+440*z^7+99*z^8+10*z^9,?_⟩
  ring

lemma recover_high {L : F[X]} (hm : A.Monic) (hn : A.natDegree=1)
    (hc : IsCoprime A B) (hl : L.natDegree≤1)
    (hd : A^2∣1-B^10*L)
    (ht : T.natDegree<8) (he : A^8∣C u*(A^6*B^6)-B^16*T) :
    T=C u*(A^6*L) := by
  apply Outer.agree (hm.pow 8) _ (show T.natDegree≤7 by omega)
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le_of_le (by rw [hm.natDegree_pow,hn,mul_one]) hl
  · apply (show IsCoprime (A^8) (B^16) from hc.pow).dvd_of_dvd_mul_left
    have hh : A^8∣A^6*(1-B^10*L) := by
      rw [show (8:ℕ)=6+2 by decide,pow_add];exact mul_dvd_mul_left _ hd
    convert dvd_sub (dvd_mul_of_dvd_right hh (C u*B^6)) he using 1
    ring
  rw [hm.natDegree_pow,hn];decide

lemma recover_low (hm : A.Monic) (hn : A.natDegree=1) (hc : IsCoprime A B)
    (ht : T.natDegree<4) {k : F} (hk : A∣1-B^5*C k)
    (he : A^4∣C u*(A^3*B^3)-B^8*T) :
    T=C (u*k)*A^3 := by
  apply Outer.agree (hm.pow 4) _ (show T.natDegree≤3 by omega)
  · exact (natDegree_C_mul_le _ _).trans (by rw [hm.natDegree_pow,hn,mul_one])
  · apply (show IsCoprime (A^4) (B^8) from hc.pow).dvd_of_dvd_mul_left
    have hh : A^4∣A^3*(1-B^5*C k) := by
      rw [show (4:ℕ)=3+1 by decide,pow_add,pow_one];exact mul_dvd_mul_left _ hk
    rw [map_mul]
    convert dvd_sub (dvd_mul_of_dvd_right hh (C u*B^3)) he using 1
    ring
  rw [hm.natDegree_pow,hn];decide

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma high_read [CharP (ResidueField V) 13] {H : ResidueField V}
    (hH : C (π z.a)*f.A.map π=C H*(X^6*(X-1)^6)) :
    C (π z.a)*r.upper.T.map π=C H*(X^6*(1+10*X)) ∧
    C (π z.a)*r.upper.D.map π=C H*((X-1)^6*(1-10*(X-1))) := by
  have hx := multiply_condition (π z.a) r.upperL
  have hy := multiply_condition (π z.a) r.upperR
  rw [hH] at hx
  rw [mul_add,hH,← map_mul,z.shapeA.1,map_zero,add_zero,mul_comm (X^6) ((X-1)^6)] at hy
  have ht : X^2∣1-((X: (ResidueField V)[X])-1)^10*(1+10*X) := by
    convert inverse_ten (-(X:(ResidueField V)[X])) using 1 <;> ring
  exact ⟨recover_high monic_X natDegree_X coprime01 (by compute_degree) ht
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt r.upper.degT)) hx,
    recover_high (Triple.y_monic _) (by simpa using natDegree_X_sub_C (1:ResidueField V))
      coprime01.symm (by compute_degree)
      (by simpa only [add_sub_cancel_left,add_sub_cancel] using inverse_ten ((X:(ResidueField V)[X])-1))
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt r.upper.degD)) hy⟩

lemma low_read {j : ResidueField V} (hj : C (π z.b)*f.J.map π=C j*(X^3*(X-1)^3)) :
    C (π z.b)*r.lower.T.map π=C (-j)*X^3 ∧
    C (π z.b)*r.lower.D.map π=C j*(X-1)^3 := by
  have hx := multiply_condition (π z.b) r.lowerL
  have hy := multiply_condition (π z.b) r.lowerR
  rw [hj] at hx
  rw [hj,mul_comm (X^3) ((X-1)^3)] at hy
  have hL : X∣1-((X:(ResidueField V)[X])-1)^5*C (-1) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp;ring
  have hR : X-1∣1-(X:(ResidueField V)[X])^5*C 1 := by
    rw [← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot]
    simp
  have hl := recover_low monic_X natDegree_X coprime01
    ((natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt r.lower.degT)) hL hx
  have hr := recover_low (Triple.y_monic _) (by simpa using natDegree_X_sub_C (1:ResidueField V))
    coprime01.symm ((natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt r.lower.degD)) hR hy
  rw [mul_neg_one] at hl
  rw [mul_one] at hr
  exact ⟨hl,hr⟩

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
