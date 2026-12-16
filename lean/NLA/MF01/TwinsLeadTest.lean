import NLA.MF01.TwinsInclinedOrders

/-! Adding the sixth coordinate to the fifth while compensating the skew
coordinate preserves the transverse test. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


section
variable {R : Type*} [CommRing R]
noncomputable def shiftRow (A : Row → R) : Row → R
  | .sixth => A .sixth
  | .fifth => A .fifth+A .sixth
  | .skew => A .skew-6*A .sixth

lemma Common.shiftRow {A E K : Row → R} (p : Common A E K 1 1) :
    Common (Twins.shiftRow A) (Twins.shiftRow E) (Twins.shiftRow K) 1 1 := by
  obtain ⟨u,v,hn,he⟩ := p
  refine ⟨u,v,hn,?_⟩
  intro i
  cases i
  · exact he .sixth
  · simp only [Twins.shiftRow];linear_combination he .fifth+he .sixth
  simp only [Twins.shiftRow];linear_combination he .skew-6*he .sixth

lemma shift_transverse (l : R) (A : Row → R) :
    transverse l (shiftRow A)=transverse l A := by
  simp only [transverse,shiftRow,tilt];ring

lemma shift_fifth {B J : R[X]} (l : R) (hd : J.natDegree≤6) :
    tilt l (shiftRow (project B J)) .fifth=tilt l (project B J) .fifth+J.coeff 6 := by
  have hh : rem8 B J=J := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  simp only [tilt,shiftRow,project,hh];ring
end

variable {l m k : V} {T : V[X]}

structure OuterReadings (z : Chart r) (H : ResidueField V) (Q : V[X]) (l : V) : Prop where
  low : AtOrder z.t (tilt l (project c.B z.J) .fifth) (innerTwo z.Q z.W-z.leftTwo)
  high : AtOrder z.t (tilt l (project c.B Q) .fifth)
    (squareReading H (z.Q.map π) (z.W.map π)-squareReading H (z.P.map π) (z.U.map π))
  lower : z.t^2∣transverse l (project c.B z.J)
  upper : z.t^2∣transverse l (project c.B Q)

lemma Measured.outer_readings [CharP (ResidueField V) 13]
    (h : Measured z H 0 I Z Q w) (a : Basis z.t c.B l m T) :
    OuterReadings z H Q l := by
  obtain ⟨k,hk,_,ha,hc⟩ := h.toInitial.first_transverse a
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨L,R,hj,hL,hR⟩ := h.square_jets e
  obtain ⟨hl,hr⟩ := h.square_two e hL hR
  obtain ⟨hq,ht⟩ := hj.transverse_read h.square_degree z.small hk a.exact7
  have hz : π (Q.coeff 6)=0 := by rw [← coeff_map,h.smallQ,coeff_zero]
  rw [mul_zero,sub_zero] at ha
  rw [hz,mul_zero,sub_zero,hl,hr] at hq
  exact ⟨ha,hq,hc.dvd,ht.dvd⟩

end MF01.LastGate.ContactLift.Ends.Twins
