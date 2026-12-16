import NLA.MF01.TwinsSquareLead

/-! When the right center is zero, the leading coefficients of the two
outer columns are the negatives of their respective fifth readings. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


section
variable {R : Type*} [CommRing R] {P U : R[X]}

noncomputable def response7 (P : R[X]) := 8*odd57 P-3*(P^2).coeff 6

lemma odd_linear (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (hu : U.natDegree≤4) (ha : U.coeff 4=1) (hs : (U^2-P).natDegree≤3)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) :
    2*oddResponse P U=8*odd55 P*P.coeff 5+response7 P*P.coeff 7 := by
  have h7 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<7))
  rw [coeff_sub,sq U,(leading_pair hu hu).2,ha] at h7
  rw [oddResponse,(odd_system hd ht h9 h11).1,response7]
  linear_combination -3*(P^2).coeff 6*h7
end

variable [CharP (ResidueField V) 13]

lemma Initial.axis_response (h : Initial z H 0)
    (a : HighCenter (z.Q.map π) (z.W.map π) H 0 b) :
    AtOrder z.t (oddResponse z.Q z.W) (10*b^6) ∧
    oddOffset H (z.Q.map π) (z.W.map π)=11*b^6 ∧
    squareShift H (z.Q.map π) (z.W.map π)+H*(10*b^6)=0 := by
  have ha : Read (z.Q.map π) (z.W.map π) (two 0 b) H 0 := by
    simpa [highCubic,four,two] using a.input
  obtain ⟨p0,p1,p2,p3,p4,_,p6,_,_,_,u2,u3⟩ := ha.short_two.axis
  have hp := Outer.thirteen (R:=ResidueField V)
  have h4 : ((z.Q.map π)^2).coeff 4=4*b^6 := by
    simp only [sq (z.Q.map π),conv_n,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.reduceSub,p0,p1,p2,p3,p4]
    linear_combination 17*b^6*hp
  obtain ⟨v,hv,hv'⟩ := (h.axis_orders a).1
  have he := odd_linear z.fitQ.degree z.fitQ.top z.fitW.degree z.fitW.top z.stepR
    (z.exactR 9 (by decide) (by decide)) (z.exactR 11 (by decide) (by decide))
  rw [z.odd_right.1,hv] at he
  refine ⟨?_,?_,?_⟩
  · apply AtOrder.scalar (a:=2) (y:=(response7 z.Q-8*odd55 z.Q*z.Q.coeff 6)*v)
    · rw [map_ofNat];exact two_unit13
    · linear_combination he
    simp only [response7,odd55,odd57,map_mul,map_add,map_pow,map_sub,map_ofNat,hv',
      ← coeff_map,Polynomial.map_pow,h.right.sixth,a.upper,p0,p2,p4,p6]
    linear_combination -11948*b^6*hp
  · rw [oddOffset,u3,h4]
    linear_combination -7*b^6*hp
  rw [squareShift,squareReading,a.entry,u3,h4,u2,a.upper]
  linear_combination -860*b^11*hp

end MF01.LastGate.ContactLift.Ends.Twins
