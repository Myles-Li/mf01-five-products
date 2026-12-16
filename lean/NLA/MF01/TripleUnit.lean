import NLA.MF01.TripleRaised

/-! Exclude all square directions in the normalized 12+20 block.
A second application of the earlier fourth-root obstruction avoids
a new factorization at the inner scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

omit [CharP (ResidueField V) 13] in
lemma Chart.monic (z : Chart r) : (z.P^2-z.gap).Monic := by
  have hp := monic_of_natDegree_le_of_coeff_eq_one 10 z.first.degree z.first.top
  have hn := natDegree_eq_of_le_of_coeff_ne_zero z.first.degree (z.first.top.trans_ne one_ne_zero)
  apply (hp.pow 2).sub_of_left
  apply degree_lt_degree
  rw [hp.natDegree_pow,hn]
  exact z.gap_degree.trans (by decide)

lemma Layer.no_divide (h : Layer z) (hd : π h.δ=0)
    {a : ResidueField V} (ha : a≠0) (hp : z.P.map π=X^8*(X+C a)^2)
    (hq : z.Q.map π=X^4*(X+C a)) : ¬C h.δ∣z.step := by
  rintro ⟨D,hD⟩
  have he : z.P^2-(z.P^2-z.gap)=C h.δ*h.W := by rw [sub_sub_cancel,h.factor]
  have h0 : (X+C a).eval 0≠0 := by simp [ha]
  have hs := Quarter.improve h.nonzero hd z.monic z.contact hq hp h0 hD he
  have hn := (natDegree_le_of_dvd hs h.unitW).trans h.atMost
  rw [natDegree_X_pow] at hn
  exact (by decide : ¬8≤5) hn

theorem Layer.unit (h : Layer z) : π h.δ≠0 := by
  intro hd
  obtain ⟨a,ha,hp,hq,hw⟩ := h.model.double (h.eight hd)
  have hj : ¬(X-1)^2∣f.J.map π := fun hh => hw (h.leading hh)
  obtain ⟨η,k,L,H,hη,hk,hL,hH,hn⟩ := scaled z.step 0 h.nonzero
  have hk0 : π k=0 := by
    by_contra hh
    obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit k).mp hh).exists_right_inv
    apply h.no_divide hd ha hp hq
    exact ⟨C v*L,by rw [hL,hk,← mul_assoc,← map_mul,mul_assoc,hv,mul_one]⟩
  have hnL : L.map π≠0 := by
    have hz := (mul_eq_zero.mp hH.symm).resolve_left (C_ne_zero.mpr hη)
    simpa [hk0,hz] using hn
  have hdeg := z.renormalize hη hL hj
  have he : (X:V[X])^14∣z.P^2-C η*(C k*h.W) := by
    rw [← mul_assoc,← map_mul,← hk,← h.factor]
    exact z.contact
  have hs := Quarter.lower_wr (n:=13) (S:=z.P) (B:=z.Q) (J:=L) (A:=C k*h.W)
    hη monic_X hL (by rw [Polynomial.map_mul,Polynomial.map_C,hk0,map_zero,zero_mul]) he
  have hsq : z.P.map π=(z.Q.map π)^2 := by rw [hp,hq];ring
  rw [Polynomial.map_X,hsq] at hs
  have hl := Quarter.lift_order (s:=4) (t:=0) (W:=X+C a) (B:=z.Q.map π) (J:=L.map π)
    (by simp [ha]) (by decide) (by decide) (by rw [map_zero,sub_zero,hq])
    (by rw [map_zero,sub_zero];exact hs)
  rw [map_zero,sub_zero] at hl
  have hh := (natDegree_le_of_dvd hl hnL).trans hdeg
  rw [natDegree_X_pow] at hh
  exact (by decide : ¬6-4≤1) hh

def Survives (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Block f) (r : Roots g) (z : Chart r) (h : Layer z),
    Model (z.P.map π) (z.Q.map π) (h.W.map π) (π h.δ) ∧ π h.δ≠0

theorem avoid (h : Localized c) : Survives c := by
  obtain ⟨f,g,r,z,a,ha⟩ := h
  exact ⟨f,g,r,z,a,ha,a.unit⟩

end MF01.LastGate.ContactLift.Ends.Triple
