import NLA.MF01.TwinsPureEven

/-! The odd coefficients to first order on the remaining quartic input. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

structure PureInput (z : Chart r) (d : ResidueField V) : Prop extends OriginalRows z where
  liveD : d≠0
  input : Read (z.P.map π) (z.U.map π) (Twins.four 0 0 0 d) 0 0

lemma PureInput.base (a : PureInput z d) :
    π (z.P.coeff 6)=0 ∧ π (z.P.coeff 4)=7*d ∧
    π (z.P.coeff 2)=0 ∧ π (z.P.coeff 0)=21*d^2 ∧
    π (z.U.coeff 2)=0 ∧ π (z.U.coeff 0)=10*d := by
  obtain ⟨h6,h4,h2,h0,hu,hv,_⟩ := a.input.even_rows
  simp only [← coeff_map,h6,h4,h2,h0,hu,hv]
  simp

lemma pure_odd_rows {R : Type*} [CommRing R] {P : R[X]}
    (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) :
    2*P.coeff 3= -2*(P.coeff 5*P.coeff 6+P.coeff 4*P.coeff 7) ∧
    2*P.coeff 1= -2*(P.coeff 3*P.coeff 6+P.coeff 4*P.coeff 5+P.coeff 2*P.coeff 7) := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [sq P,conv_n] at h9 h11
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),
    hz 11 (by decide)] at h9 h11
  constructor
  · linear_combination h11
  linear_combination h9

variable [CharP (ResidueField V) 13]

lemma PureInput.pivot (a : PureInput z d) :
    π (odd77 z.P)= -2*d^2 ∧ π (odd75 z.P)=0 ∧
    π (z.P.coeff 0-(z.P.coeff 4)^2)= -2*d^2 ∧ -2*d^2≠0 := by
  obtain ⟨h6,h4,h2,h0,_⟩ := a.base
  have he : π (z.P.coeff 0-(z.P.coeff 4)^2)= -2*d^2 := by
    rw [map_sub,map_pow,h4,h0]
    linear_combination -2*d^2*(Outer.thirteen (R:=ResidueField V))
  refine ⟨?_,?_,he,mul_ne_zero (neg_ne_zero.mpr two_unit13) (pow_ne_zero _ a.liveD)⟩
  · rw [odd77,map_add,map_sub,map_mul,h6,zero_mul,← he,map_sub];ring
  rw [odd75,map_add,map_mul,h6,h2,zero_mul,zero_add]

lemma PureInput.odd (a : PureInput z d) :
    AtOrder z.t (z.P.coeff 5) (6*d) ∧ AtOrder z.t (z.P.coeff 7) 0 ∧
    AtOrder z.t (z.P.coeff 3) 0 ∧ AtOrder z.t (z.P.coeff 1) (10*d^2) := by
  obtain ⟨h6,h4,h2,_⟩ := a.base
  obtain ⟨h77,h75,_,hn⟩ := a.pivot
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  obtain ⟨e3,e1⟩ := pure_odd_rows z.fitP.degree z.fitP.top h9 h11
  have hd : π (oddDet z.P)=4*d^4 := by
    rw [← a.input.even_zero.1]
    simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hD : π (2*oddDet z.P)≠0 := by
    rw [map_mul,map_ofNat,hd,show (4:ResidueField V)=2^2 by norm_num]
    exact mul_ne_zero two_unit13 (mul_ne_zero (pow_ne_zero _ two_unit13) (pow_ne_zero _ a.liveD))
  have f5 : AtOrder z.t (z.P.coeff 5) (6*d) := by
    have he : 2*oddDet z.P*z.P.coeff 5=
        odd77 z.P*(z.P^2).coeff 5+(-odd57 z.P)*(z.P^2).coeff 7 := by
      rw [e5,e7,oddDet];ring
    refine AtOrder.solve_linear hD he a.five a.seven ?_
    rw [map_mul,map_ofNat,hd,h77,a.input.even_zero.2.2.1];ring
  have f7 : AtOrder z.t (z.P.coeff 7) 0 := by
    have he : 2*oddDet z.P*z.P.coeff 7=
        -odd75 z.P*(z.P^2).coeff 5+odd55 z.P*(z.P^2).coeff 7 := by
      rw [e5,e7,oddDet];ring
    refine AtOrder.solve_linear hD he a.five a.seven ?_
    rw [map_neg,h75];ring
  refine ⟨f5,f7,?_⟩
  obtain ⟨x,hx,hx'⟩ := f5
  obtain ⟨y,hy,hy'⟩ := f7
  have ht : π 2≠0 := by rw [map_ofNat];exact two_unit13
  have f3 : AtOrder z.t (z.P.coeff 3) 0 := by
    rw [hx,hy] at e3
    refine AtOrder.scalar ht (y:= -2*(x*z.P.coeff 6+z.P.coeff 4*y)) ?_ ?_
    · linear_combination e3
    simp [h6,hy']
  refine ⟨f3,?_⟩
  obtain ⟨u,hu,hu'⟩ := f3
  rw [hu,hx,hy] at e1
  refine AtOrder.scalar ht (y:= -2*(u*z.P.coeff 6+z.P.coeff 4*x+z.P.coeff 2*y)) ?_ ?_
  · linear_combination e1
  simp only [map_neg,map_mul,map_add,map_ofNat,hu',h4,hx',hy']
  linear_combination -8*d^2*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
