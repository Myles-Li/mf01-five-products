import NLA.MF01.ContactRegular

/-! Interpolate mod two separated monic factors in the valuation
ring by normalizing the actual remainder. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma join_mod {P Q R : V[X]} {d : V}
    (hd : d≠0) (hm : Q.Monic) (hn : R.Monic) (hi : Q*R≠1)
    (hc : IsCoprime (Q.map π) (R.map π))
    (hq : Q∣P) (hr : R∣P-C d) :
    ∃ H W : V[X], P=Q*R*W+C d*H ∧ Q∣H ∧ R∣H-1 ∧
      H.natDegree<(Q*R).natDegree := by
  let M := Q*R
  let Z := P %ₘ M
  let W := P /ₘ M
  have hM : M.Monic := hm.mul hn
  have he : Z+M*W=P := modByMonic_add_div _ _
  have hs : Z.natDegree<M.natDegree := natDegree_modByMonic_lt P hM hi
  obtain ⟨t,k,B,Y,ht,hk,hb,hy,hp⟩ := scaled Z 0 hd
  have h0 := (mul_eq_zero.mp hy.symm).resolve_left (C_ne_zero.mpr ht)
  have h1 : Q∣M*W := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h2 : R∣M*W := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hQ : Q∣Z := (dvd_add_left h1).mp (by rw [he];exact hq)
  have hR : R∣Z-C d := by
    apply (dvd_add_left h2).mp
    rw [sub_add_eq_add_sub,he]
    exact hr
  have hku : π k≠0 := by
    intro hx
    have hB : B.map π≠0 := by simpa [hx,h0] using hp
    rw [hb] at hQ
    rw [hb,hk,map_mul,← mul_sub] at hR
    have hq' := Polynomial.map_dvd π (cancel_scalar ht hm hQ)
    have hr' := Polynomial.map_dvd π (cancel_scalar ht hn hR)
    rw [Polynomial.map_sub,Polynomial.map_C,hx,map_zero,sub_zero] at hr'
    have hm' : M.map π∣B.map π := by
      rw [show M=Q*R from rfl,Polynomial.map_mul]
      exact hc.mul_dvd hq' hr'
    have hh := natDegree_le_of_dvd hm' hB
    rw [hM.natDegree_map] at hh
    rw [hb,natDegree_C_mul ht] at hs
    exact (natDegree_map_le.trans_lt hs).not_ge hh
  obtain ⟨r,hr⟩ := ((residue_ne_zero_iff_isUnit k).mp hku).exists_right_inv
  let H := C r*B
  have hH : Z=C d*H := by
    rw [hb,hk,show H=C r*B from rfl,← mul_assoc,← map_mul,mul_assoc,hr,mul_one]
  rw [hH] at he hQ hR hs
  rw [natDegree_C_mul hd] at hs
  rw [show C d*H-C d=C d*(H-1) by ring] at hR
  exact ⟨H,W,he.symm.trans (add_comm _ _),cancel_scalar hd hm hQ,
    cancel_scalar hd hn hR,hs⟩

end MF01.LastGate.ContactLift.Pair
