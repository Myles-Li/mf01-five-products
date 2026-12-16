import NLA.MF01.TwinsEqualFifth

/-! In the equal-scale case the two cubic readings require only the odd system. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}
variable {b : ResidueField V} {L : V[X]}


variable [CharP (ResidueField V) 13]

lemma EqualFifth.cubics (a : EqualFifth z I s P U b L) :
    AtOrder z.t ((z.P^2).coeff 3) (11*b^7) ∧ AtOrder z.t (z.U.coeff 3) (8*b) := by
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
  · refine AtOrder.solve_linear (hd.trans_ne hD) he a.left5 a.left7 ?_
    rw [hd,hn,hc,a.input.even_six.1]
    linear_combination 22*b^15*hp
  refine AtOrder.solve_linear ?_ hf a.left5 a.left7 ?_
  · rw [map_mul,map_ofNat,hd]
    exact mul_ne_zero (by rw [show (4:ResidueField V)=2^2 by norm_num]
                          exact pow_ne_zero _ two_unit13) hD
  rw [map_mul,map_ofNat,hd,ho,hg,a.input.even_six.1]
  linear_combination 25*b^9*hp

end MF01.LastGate.ContactLift.Ends.Twins
