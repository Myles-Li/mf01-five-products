import NLA.MF01.ContactRootQuotient

/-! Transfer a square identity from the original integral ring to
a quotient which may have zero divisors. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {K : Type*} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 13]
variable {R : Type*} [CommRing R] {φ : V →+* R}
variable {d : V} {H S W A J : V[X]} {U : (ResidueField V)[X]}
local notation "π" => residue V

theorem lift_square (hd : d≠0) (hm : H.Monic) (hn : H≠1) (hφ : φ d=0)
    (he : S^2=H^2*W+C d*A) (hs : S.map π=H.map π*U) (hc : IsCoprime (H.map π) U) :
    ∃ D L, S=H*D+C d*L ∧ D.map π=U ∧ S.map φ=H.map φ*D.map φ ∧
      W.map φ=(D.map φ)^2 ∧ H.map φ∣A.map φ := by
  have hdv : H^2∣S^2-C d*A := by rw [he,add_sub_cancel_right];exact dvd_mul_right _ _
  obtain ⟨D,L,hD,hU⟩ := root_quotient hd hm hn hdv hs hc
  have hs' : S.map φ=H.map φ*D.map φ := by
    rw [hD,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      hφ,map_zero,zero_mul,add_zero]
  refine ⟨D,L,hD,hU,hs',?_,?_⟩
  · have ht := congrArg (Polynomial.map φ) he
    rw [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_C,hφ,map_zero,zero_mul,add_zero,hs',mul_pow] at ht
    exact ((hm.map φ).pow 2).isRegular.left ht.symm
  have hh : H∣A-C d*L^2 := by
    apply cancel_scalar hd hm
    refine ⟨H*(D^2-W)+2*C d*L*D,?_⟩
    rw [hD] at he
    linear_combination -he
  simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hφ,map_zero,
    zero_mul,sub_zero] using Polynomial.map_dvd φ hh

theorem close_gap (hd : d≠0) (hm : H.Monic) (hn : H≠1)
    (he : S^2=H^2*W+C d*A+J) (hj : J.natDegree<H.natDegree)
    (hs : S.map π=H.map π*U) (hc : IsCoprime (H.map π) U) :
    C d∣J := by
  obtain ⟨t,k,B,Y,ht,hk,hb,hy,hp⟩ := scaled J 0 hd
  have hz := (mul_eq_zero.mp hy.symm).resolve_left (C_ne_zero.mpr ht)
  have hdiv : H^2∣S^2-C t*(C k*A+B) := by
    refine ⟨W,?_⟩
    rw [hk,map_mul,hb] at he
    linear_combination he
  have hs' := regular ht hm hn hdiv hs hc
  have hu : π k≠0 := by
    intro hh
    have hB : B.map π≠0 := by simpa [hh,hz] using hp
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hh,map_zero,zero_mul,zero_add] at hs'
    have ht' := natDegree_le_of_dvd hs' hB
    rw [hm.natDegree_map] at ht'
    rw [hb,natDegree_C_mul ht] at hj
    exact (natDegree_map_le.trans_lt hj).not_ge ht'
  obtain ⟨l,hi⟩ := ((residue_ne_zero_iff_isUnit k).mp hu).exists_right_inv
  exact ⟨C l*B,by rw [hb,hk,← mul_assoc,← map_mul,mul_assoc,hi,mul_one]⟩

end MF01.LastGate.ContactLift.Outer
