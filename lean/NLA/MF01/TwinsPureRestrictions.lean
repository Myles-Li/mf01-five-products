import NLA.MF01.TwinsPureMinors

/-! Necessary conditions in the two cubic regimes. The only case with
both middle amplitudes zero forces the fifth scale to be strict. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

lemma OuterPair.cubic_case (o : OuterPair z I Q s v m p q P U d)
    (h : Depth z H j I Z Q w) (hv : π v≠0) :
    innerTwo P U=10*((π v)^2*d^2) := by
  have t := o.tests h
  have hq := (o.narrow.cases.resolve_left (fun e => hv e.1)).2.2
  have hm : π (m*p)≠0 := (congrArg π o.narrow.balance.main).symm.trans_ne hv
  rw [map_mul] at hm
  have hp := mul_ne_zero_iff.mp hm
  have hd := o.input.liveD
  have h8 : (8:ResidueField V)≠0 := by
    rw [show (8:ResidueField V)=2^3 by norm_num];exact pow_ne_zero _ two_unit13
  rw [hq,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_mul,zero_sub,neg_mul,
    mul_assoc ((π p)^2),← sq] at t
  exact t.cubic (mul_ne_zero (mul_ne_zero hp.1 (pow_ne_zero _ hp.2)) (pow_ne_zero _ hd))
    (mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ (mul_ne_zero h8 (pow_ne_zero _ hd))))

lemma OuterPair.high_case (o : OuterPair z I Q s v m p q P U d)
    (h : Depth z H j I Z Q w) (hv : π v=0) (hb : innerTwo P U≠0) :
    (π p=0 ∧ rho (P.map π) (U.map π)=0) ∨
      8*rho (P.map π) (U.map π)^2+innerTwo P U*innerSix P^2=0 := by
  have t := o.tests h
  have h8 : (8:ResidueField V)≠0 := by
    rw [show (8:ResidueField V)=2^3 by norm_num];exact pow_ne_zero _ two_unit13
  have ha := mul_ne_zero h8 (pow_ne_zero 3 o.input.liveD)
  have hm : π m=0 := by
    rw [o.narrow.balance.main,map_mul] at hv
    rcases o.narrow.balance.mark with hp|hq
    · rwa [hp,map_one,mul_one] at hv
    have hs := o.narrow.balance.other
    rw [hq,mul_one] at hs
    rw [← hs,map_pow,o.narrow.small];ring
  rw [hv,hm,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_mul,zero_mul] at t
  by_cases he : (π q)^2*rho (P.map π) (U.map π)=0
  · rw [he] at t
    have hp := t.silent hb ha
    have hq : π q≠0 := by
      rcases o.narrow.balance.mark with hu|hu
      · rw [hu,map_one] at hp;exact (one_ne_zero hp).elim
      rw [hu,map_one];exact one_ne_zero
    exact .inl ⟨hp,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq)⟩
  exact .inr (t.visible hb ha (o.high hv).1 he)

end MF01.LastGate.ContactLift.Ends.Twins
