import NLA.MF01.ContactMixApply

/-! The coupled two-scale obstruction for each actual integral unit.
A low correction with the prescribed first direction is impossible
whenever the second gap is nonzero and has the stated contacts. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem obstruction (c : IntegralUnit V 12 14) {t z u v : ResidueField V}
    {D : (ResidueField V)[X]} {d k : V} {Q A : V[X]}
    (he : c.reduce.S=T (ResidueField V)*D)
    (hD : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0)
    (hd : d≠0) (hk : k≠0) (hk0 : π k=0) (hz : z≠0)
    (hq : Q.natDegree≤6) (hQ : Q.map π=C z*base t)
    (hg : c.S^2-c.P=C d*Q+C (d*k)*A)
    (hn : A.map π≠0)
    (hl : X^5∣A.map π) (hr : (X-1)^7∣A.map π+C u-C v*base t) : False := by
  obtain ⟨L,E,hs,h,hmin⟩ := Mixed.after_sub c hd hk hk0 hq hg
  rw [hQ] at hmin
  have hA : A.natDegree≤12 := by
    have hh : (c.S^2-c.P-C d*Q).natDegree≤12 :=
      (natDegree_sub_le _ _).trans (max_le c.prog.degG
        ((natDegree_C_mul_le _ _).trans (hq.trans (by decide))))
    rwa [hg,add_sub_cancel_left,natDegree_C_mul (mul_ne_zero hd hk)] at hh
  exact mixed_false c.reduce.prog.toSix he hD ht
    (third (natDegree_map_le.trans hA) hn hl hr) hs h hz hmin

end MF01.LastGate.ContactLift.Pair
