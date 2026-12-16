import NLA.MF01.ContactDifferential

/-! At an endpoint with no additional root, half of the contact
persists in the leading gap. The scale d is arbitrary and need not
generate the maximal ideal. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

theorem regular [CharP (ResidueField V) 13] {S H Z : V[X]} {d : V}
    (hd : d≠0) (hm : H.Monic) (hn : H≠1) (hc : H^2∣S^2-C d*Z)
    {D : (ResidueField V)[X]} (hs : S.map π=H.map π*D)
    (hg : IsCoprime (H.map π) D) : H.map π∣Z.map π := by
  let W := S %ₘ H
  let Q := H*(S /ₘ H)
  have hw : W.map π=0 := by
    rw [show W=_ from rfl,map_modByMonic π hm,hs]
    exact (modByMonic_eq_zero_iff_dvd (hm.map π)).mpr (dvd_mul_right _ _)
  have he : W+Q=S := modByMonic_add_div _ _
  have hq : Q.map π=H.map π*D := by
    have ht := congrArg (Polynomial.map π) he
    rwa [Polynomial.map_add,hw,zero_add,hs] at ht
  obtain ⟨t,k,B,Y,ht,heq,hb,hy,hp⟩ := scaled W 0 hd
  have h0 := (mul_eq_zero.mp hy.symm).resolve_left (C_ne_zero.mpr ht)
  have h1 : H^2 ∣ B*(S+Q)-C k*Z := by
    apply cancel_scalar ht (hm.pow 2)
    have hi : H^2∣Q^2 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
    rw [hb] at he
    rw [show C t*(B*(S+Q)-C k*Z)=S^2-C d*Z-Q^2 by
      rw [heq,map_mul];linear_combination (S+Q)*he]
    exact dvd_sub hc hi
  have h2 := Polynomial.map_dvd π h1
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_C,hs,hq] at h2
  have hm' := hm.map π
  have hk : π k≠0 := by
    intro hk
    have hB : B.map π≠0 := by simpa [hk,h0] using hp
    rw [hk,map_zero,zero_mul,sub_zero,sq,
      show B.map π*(H.map π*D+H.map π*D)=H.map π*(D*(C 2*B.map π)) by
        rw [map_ofNat];ring] at h2
    have h3 := hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hm'.ne_zero).mp h2)
    have h4 := natDegree_le_of_dvd (cancel_scalar two_unit13 hm' h3) hB
    have h5 : W.natDegree<H.natDegree := natDegree_modByMonic_lt S hm hn
    rw [hb,natDegree_C_mul ht] at h5
    rw [hm.natDegree_map] at h4
    exact (natDegree_map_le.trans_lt h5).not_ge h4
  have h3 : H.map π∣B.map π*(H.map π*D+H.map π*D) :=
    dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) _
  exact cancel_scalar hk hm' ((dvd_sub_right h3).mp
    ((dvd_pow_self _ (by decide : 2≠0)).trans h2))

end MF01.LastGate.ContactLift
