import NLA.MF01.TripleDouble

/-! If the leading scaled output is a square, regularity raises
the residual multiplicity to eight. At a fresh normalization of
the lower error its degree is at most one. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

lemma Chart.renormalize (z : Chart r) {η : V} {L : V[X]} (hη : η≠0)
    (he : z.step=C η*L) (hj : ¬(X-1)^2∣f.J.map π) :
    (L.map π).natDegree≤1 := by
  obtain ⟨i,hi,hu⟩ := range_one (mt (r.lower_order (by decide : 2≤5)).mp hj)
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨w,hw⟩ : η*z.t^9∣f.b := by
    have h := z.read_step i
    obtain ⟨u,ht⟩ := pow_dvd_pow z.t (by omega : 9≤10-i)
    rw [he,coeff_C_mul,ht] at h
    exact ⟨L.coeff i*u*v,by linear_combination v*h-f.b*hv⟩
  have hl := z.step_degree
  rw [he,natDegree_C_mul hη] at hl
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_map]
  by_cases h4 : 4 < j
  · rw [coeff_eq_zero_of_natDegree_lt (hl.trans_le h4),map_zero]
  have h := z.read_step j
  rw [hw,he,coeff_C_mul,show (9:ℕ)=10-j+(j-1) by omega,pow_add] at h
  have hq : L.coeff j=z.t^(j-1)*w*atOne r.D j := by
    apply mul_left_cancel₀ hη
    apply mul_right_cancel₀ (pow_ne_zero (10-j) z.live)
    linear_combination -h
  rw [hq,map_mul,map_mul,map_pow,z.small,zero_pow (by omega : j-1≠0),zero_mul,zero_mul]

variable [CharP (ResidueField V) 13]

lemma Layer.eight (h : Layer z) (hd : π h.δ=0) : X^8∣z.P.map π := by
  have hg := h.model.gap
  rw [hd,map_zero,zero_mul,sub_zero,show (14:ℕ)=7*2 by decide,pow_mul] at hg
  obtain ⟨H,hH⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp hg
  rw [hH,show (8:ℕ)=7+1 by decide,pow_add,pow_one]
  apply mul_dvd_mul_left
  by_contra hh
  have hc : IsCoprime (((X:V[X])^7).map π) H := by
    rw [Polynomial.map_pow,Polynomial.map_X]
    exact (irreducible_X.coprime_iff_not_dvd.mpr hh).pow_left
  have he : z.P.map π=((X:V[X])^7).map π*H := by rw [Polynomial.map_pow,Polynomial.map_X,hH]
  have hi : (X:V[X])^7≠1 := by intro e;simpa using congrArg (eval 0) e
  have hu : ((X:V[X])^7)^2∣z.P^2-C h.δ*h.W := by rw [← pow_mul,← h.factor];exact z.contact
  have ht := regular h.nonzero (monic_X.pow 7) hi hu he hc
  rw [Polynomial.map_pow,Polynomial.map_X] at ht
  have hn := (natDegree_le_of_dvd ht h.unitW).trans h.atMost
  rw [natDegree_X_pow] at hn
  exact (by decide : ¬7≤5) hn

end MF01.LastGate.ContactLift.Ends.Triple
