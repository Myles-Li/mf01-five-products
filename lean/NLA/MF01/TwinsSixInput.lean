import NLA.MF01.TwinsRecovered

/-! The recovered fifth row gives the cubic readings for a nonzero
quadratic term without any restriction on the right secondary scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V} {x y u v : V}


structure SixInput (z : Chart r) (b : ResidueField V) : Prop extends OriginalRows z where
  liveB : b≠0
  input : Read (z.P.map π) (z.U.map π) (Twins.four 0 b 0 (6*b^2)) 0 0

variable [CharP (ResidueField V) 13]
lemma SixInput.cubics (a : SixInput z b) :
    AtOrder z.t ((z.P^2).coeff 3) (11*b^7) ∧ AtOrder z.t (z.U.coeff 3) (8*b) := by
  have h5 := a.five
  rw [a.input.even_six.2.2.1] at h5
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  obtain ⟨h3,hu⟩ := odd_cubic z.fitP.degree z.fitP.top h9 h11 z.fitU.degree z.fitU.top z.stepL
  obtain ⟨he,hf⟩ := cubic_identity e5 e7 h3 hu
  have hd : π (oddDet z.P)=oddDet (z.P.map π) := by
    simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hn : π (cubicNum z.P)=cubicNum (z.P.map π) := by
    simp only [cubicNum,cubic5,cubic7,odd77,odd75,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have ho : π (-odd75 z.P)= -odd75 (z.P.map π) := by
    simp only [odd75,map_neg,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hD := (a.input.even_relation
    (mul_ne_zero (show (6:ResidueField V)≠0 from by
      exact_mod_cast (show ((6:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣6)
        ((CharP.cast_eq_zero_iff _ 13 6).mp hz))) (pow_ne_zero _ a.liveB)) (.inr rfl)).1
  obtain ⟨hc,hg,_,_⟩ := a.input.cubic_six
  have hp := Outer.thirteen (R:=ResidueField V)
  constructor
  · refine AtOrder.solve_linear (hd.trans_ne hD) he h5 a.seven ?_
    rw [hd,hn,hc,a.input.even_six.1]
    linear_combination 22*b^15*hp
  refine AtOrder.solve_linear ?_ hf h5 a.seven ?_
  · rw [map_mul,map_ofNat,hd]
    exact mul_ne_zero (by rw [show (4:ResidueField V)=2^2 by norm_num]
                          exact pow_ne_zero _ two_unit13) hD
  rw [map_mul,map_ofNat,hd,ho,hg,a.input.even_six.1]
  linear_combination 25*b^9*hp


lemma SixInput.first_odd (a : SixInput z b) : z.t∣z.U.coeff 1 := by
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  have he : 2*oddDet z.P*z.P.coeff 5=odd77 z.P*(z.P^2).coeff 5-odd57 z.P*(z.P^2).coeff 7 := by
    rw [e5,e7,oddDet];ring
  have hd : π (oddDet z.P)=oddDet (z.P.map π) := by
    simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hn : π (oddDet z.P)≠0 := by
    rw [hd,a.input.even_six.1]
    have h5 : (5:ResidueField V)≠0 := by
      exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun hz =>
        (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
    exact mul_ne_zero h5 (pow_ne_zero _ a.liveB)
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨r,hr⟩ := (h2.mul ((residue_ne_zero_iff_isUnit _).mp hn)).exists_right_inv
  obtain ⟨u,hu,_⟩ := a.five
  obtain ⟨v,hv,_⟩ := a.seven
  rw [hu,hv] at he
  have hp : z.t∣z.P.coeff 5 :=
    ⟨r*(odd77 z.P*u-odd57 z.P*v),by linear_combination r*he-z.P.coeff 5*hr⟩
  obtain ⟨p,hp⟩ := hp
  obtain ⟨k,hk,_⟩ := a.cubics.2
  obtain ⟨w,hw⟩ := h2.exists_right_inv
  have h := coeff_eq_zero_of_natDegree_lt (z.stepL.trans_lt (by decide : 3<5))
  rw [coeff_sub,sq,conv_n] at h
  norm_num [-mul_eq_zero,Finset.sum_range_succ,z.fitU.top,hp,hk,
    coeff_eq_zero_of_natDegree_lt (z.fitU.degree.trans_lt (by decide : 4<5))] at h
  exact ⟨w*(p-2*z.U.coeff 2*k),by linear_combination w*h-z.U.coeff 1*hw⟩

end MF01.LastGate.ContactLift.Ends.Twins
