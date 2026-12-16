import NLA.MF01.ContactRegular

/-! Transfer the actual scale of the global gap to a local monic
square approximation. The remainder has degree below the local
root; no choice of a uniformizer or convergence argument is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {K : Type*} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma transfer {S R Q W A : V[X]} {d : V} {U : (ResidueField V)[X]}
    (hd : d≠0) (he : S^2-Q*W=C d*A)
    (hr : R.Monic) (hr' : R≠1) (hl : (R^2-Q).natDegree<R.natDegree)
    (hs : S.map π=R.map π*U) (hw : W.map π=U^2)
    (hc : IsCoprime (R.map π) U) :
    ∃ L : V[X], R^2-Q=C d*L ∧
      R.map π ∣ A.map π-U^2*L.map π := by
  obtain ⟨t,k,B,Y,ht,hk,hb,hy,hp⟩ := scaled (R^2-Q) 0 hd
  have hz := (mul_eq_zero.mp hy.symm).resolve_left (C_ne_zero.mpr ht)
  have hdiv : R^2∣S^2-C t*(C k*A-W*B) := by
    refine ⟨W,?_⟩
    rw [hk,map_mul] at he
    linear_combination he-W*hb
  have hm := regular ht hr hr' hdiv hs hc
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,hw] at hm
  have hu : π k≠0 := by
    intro he0
    have hn : B.map π≠0 := by simpa [he0,hz] using hp
    rw [he0,map_zero,zero_mul,zero_sub,dvd_neg] at hm
    have h1 := natDegree_le_of_dvd (hc.pow_right.dvd_of_dvd_mul_left hm) hn
    rw [hr.natDegree_map] at h1
    rw [hb,natDegree_C_mul ht] at hl
    exact (natDegree_map_le.trans_lt hl).not_ge h1
  obtain ⟨l,hi⟩ := ((residue_ne_zero_iff_isUnit k).mp hu).exists_right_inv
  let L := C l*B
  have hL : R^2-Q=C d*L := by
    rw [hb,hk,show L=C l*B from rfl,← mul_assoc,← map_mul,mul_assoc,hi,mul_one]
  refine ⟨L,hL,?_⟩
  have hdv : R^2∣S^2-C d*(A-W*L) := by
    refine ⟨W,?_⟩
    linear_combination he-W*hL
  have hn := regular hd hr hr' hdv hs hc
  rwa [Polynomial.map_sub,Polynomial.map_mul,hw] at hn

end MF01.LastGate.ContactLift
