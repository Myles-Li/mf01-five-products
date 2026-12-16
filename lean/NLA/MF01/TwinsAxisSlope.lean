import NLA.MF01.TwinsHighConflict

/-! Compare the two odd derivatives without taking a derivative in
the residue field. The thirteenth row is exact over the valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

noncomputable def highSlope (P : V[X]) := 2*(odd77 P-P.coeff 6*odd75 P)
noncomputable def lowSlope (P U : V[X]) := oddJ7 P U-P.coeff 6*oddJ5 P U

variable [CharP (ResidueField V) 13]

lemma axis_slopes {y : ResidueField V} (a : ShortTwo (P.map π) (U.map π) 0 y) :
    π (highSlope P)=9*y^4 ∧ π (lowSlope P U)=3*y^2 := by
  obtain ⟨p0,_,p2,_,p4,_,p6,_,u0,_,u2,_⟩ := a.axis
  simp only [highSlope,lowSlope,odd77,odd75,oddJ7,oddJ5,map_mul,map_sub,map_add,
    map_pow,map_ofNat,← coeff_map,p0,p2,p4,p6,u0,u2]
  have hp := Outer.thirteen (R:=ResidueField V)
  constructor
  · linear_combination -217*y^4*hp
  linear_combination -16*y^2*hp

lemma InnerRight.link_slope (n : InnerRight z s P U) :
    lowSlope P U*(P^2).coeff 7=highSlope P*(U^2-P).coeff 3 := by
  have h13 := n.vanish 13 (by decide) (by decide)
  have hd := n.octic.degree
  have ht := n.octic.top
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  rw [sq,conv_n] at h13
  norm_num [Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),hz 11 (by decide),
    hz 12 (by decide),hz 13 (by decide)] at h13
  have h5 : P.coeff 5= -P.coeff 6*P.coeff 7 := by
    apply (unit_two V (by decide : 2<13)).mul_right_inj.mp
    linear_combination h13
  have h11 := n.vanish 11 (by decide) (by decide)
  have e7 := (odd_system hd ht (n.vanish 9 (by decide) (by decide)) h11).2
  have e3 := odd_lower (unit_two V (by decide : 2<13)) hd ht h11
    n.quartic.degree n.quartic.top n.step
  rw [e7,e3,h5,lowSlope,highSlope];ring

theorem OuterPair.axis_false (o : OuterPair z I Q s v m p q P U d)
    (h : Depth z H j I Z Q w) : False := by
  obtain ⟨hp,y,hy,hr,h2,h6⟩ := o.axis h
  have n := o.narrow
  have hq : q=1 := n.balance.mark.resolve_left (by intro he;rw [he,map_one] at hp;exact one_ne_zero hp)
  have hf := n.balance.fifth.2
  rw [hq,mul_one] at hf
  obtain ⟨k,hk,hk'⟩ := n.data.right7
  rw [← hf,n.seven] at hk
  have h7 : (P^2).coeff 7=z.t*s*k := by
    apply mul_left_cancel₀ (pow_ne_zero 9 n.live)
    linear_combination hk
  change π k=3*((π q)^2*innerSix P)-_ at hk'
  rw [hq,map_one,h6,hp,zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,sub_zero,
    one_pow,one_mul] at hk'
  obtain ⟨l,hl,hl'⟩ := o.cubic
  rw [o.small_cube h,h2,zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,zero_sub] at hl'
  have hs := n.link_slope
  rw [h7,hl] at hs
  have he : lowSlope P U*k=highSlope P*l := by
    apply mul_left_cancel₀ (mul_ne_zero z.live n.live)
    linear_combination hs
  obtain ⟨hA,hB⟩ := axis_slopes hr
  have hh := congrArg π he
  rw [map_mul,map_mul,hA,hB,hk',hl'] at hh
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  apply mul_ne_zero h4 (pow_ne_zero 7 hy)
  linear_combination hh-26*y^7*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
