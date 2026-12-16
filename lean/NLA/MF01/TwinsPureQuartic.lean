import NLA.MF01.TwinsPureSix

/-! Determine the leading cubic and the two lower positive coefficients
of the quartic without separating the possible relative sizes of t and s. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

lemma quartic_three {R : Type*} [CommRing R] {U P : R[X]}
    (hd : U.natDegree≤4) (ht : U.coeff 4=1) (he : (U^2-P).natDegree≤3) :
    2*U.coeff 3=P.coeff 7 ∧ 2*U.coeff 2+(U.coeff 3)^2=P.coeff 6 ∧
      2*U.coeff 1+2*U.coeff 2*U.coeff 3=P.coeff 5 := by
  have h5 := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3<5))
  have h6 := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3<6))
  have h7 := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3<7))
  have hz (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [coeff_sub,sq U,conv_n] at h5 h6 h7
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 5 (by decide),hz 6 (by decide),
    hz 7 (by decide)] at h5 h6 h7
  exact ⟨by linear_combination h7,by linear_combination h6,by linear_combination h5⟩

variable [CharP (ResidueField V) 13]

lemma PureInput.seven_fine (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (z.t*s^6) (z.P.coeff 7) (11*(π v)^2*d) := by
  obtain ⟨⟨c,hc,hc'⟩,⟨l,hl,hl'⟩⟩ := a.even n
  obtain ⟨k,hk,hk'⟩ := (a.high n).2
  obtain ⟨x,hx,hx'⟩ := a.odd.1
  obtain ⟨h6,h4,_⟩ := a.base
  obtain ⟨h77,_,_,hn⟩ := a.pivot
  have e7 := (odd_system z.fitP.degree z.fitP.top (z.exactL 9 (by decide) (by decide))
    (z.exactL 11 (by decide) (by decide))).2
  let r := c*((z.P.coeff 6)^2-2*z.P.coeff 4)+l
  have hr : odd75 z.P=s^6*r := by unfold odd75 r;rw [hc,hl];ring
  have hr' : π r=5*(π v)^2*d^2 := by
    simp only [r,map_add,map_sub,map_mul,map_pow,map_ofNat,h6,h4,hc',hl']
    linear_combination -2*(π v)^2*d^2*(Outer.thirteen (R:=ResidueField V))
  rw [hk,hx,hr] at e7
  refine AtOrder.scalar (a:=2*odd77 z.P) (y:=k-2*r*x) ?_ ?_ ?_
  · rw [map_mul,map_ofNat,h77];exact mul_ne_zero two_unit13 hn
  · linear_combination -e7
  simp only [map_sub,map_mul,map_ofNat,h77,hk',hr',hx'];ring

lemma PureInput.quartic (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (z.t*s^6) (z.U.coeff 3) (12*(π v)^2*d) ∧
    AtOrder (s^6) (z.U.coeff 2) ((π v)^2*d) ∧ AtOrder z.t (z.U.coeff 1) (3*d) := by
  obtain ⟨e7,e6,e5⟩ := quartic_three z.fitU.degree z.fitU.top z.stepL
  obtain ⟨k,hk,hk'⟩ := a.seven_fine n
  obtain ⟨l,hl,hl'⟩ := (a.even n).1
  obtain ⟨x,hx,hx'⟩ := a.odd.1
  have h2 : π 2≠0 := by rw [map_ofNat];exact two_unit13
  have h3 : AtOrder (z.t*s^6) (z.U.coeff 3) (12*(π v)^2*d) := by
    refine AtOrder.scalar h2 (e7.trans hk) ?_
    rw [hk',map_ofNat]
    linear_combination -(π v)^2*d*(Outer.thirteen (R:=ResidueField V))
  refine ⟨h3,?_⟩
  obtain ⟨r,hr,_⟩ := h3
  rw [hr,hl] at e6
  rw [hr,hx] at e5
  constructor
  · refine AtOrder.scalar h2 (y:=l-z.t^2*s^6*r^2) ?_ ?_
    · linear_combination e6
    simp [map_ofNat,hl',z.small,mul_assoc]
  refine AtOrder.scalar h2 (y:=x-2*z.U.coeff 2*s^6*r) ?_ ?_
  · linear_combination e5
  simp [map_ofNat,hx',n.small];ring

end MF01.LastGate.ContactLift.Ends.Twins
