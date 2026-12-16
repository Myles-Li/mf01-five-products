import NLA.MF01.ContactQuarterThree
import NLA.MF01.ContactQuarterGain
import NLA.MF01.ContactNextScale

/-! The external value -3 would force a vanishing minor which
is a unit there, or a vanishing upper cubic contact with full rank. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem Front.ne_three {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Front c t) (ht : t≠0) (ht' : 1+t≠0) (hS : c.reduce.S=oct t^2) :
    t+3≠0 := by
  intro h3
  let D := (X-1)*(X+C t)^2
  have hs : c.reduce.S=T (ResidueField V)*D := by
    rw [hS,oct,T];unfold D;ring
  have hD : X-1∣D := dvd_mul_right _ _
  obtain ⟨d',u',A',J,hd',hd0,-,hg',hj,-,ha',hJ,R,hr,hR⟩ := h.scale
  obtain ⟨-,hn⟩ := shape_j h.octic hJ hr hR
  obtain ⟨d,u,A,hd,hθ,hg,hg0⟩ := jet c
  have ha : Active c.reduce.S c.reduce.B D (A.map π) (π u) := by
    refine ⟨hg0,hg0.nonconstant c.reduce.prog.degS c.reduce.prog.topS hs,?_,fun h => (h hD).elim⟩
    intro hn
    have hx : (X^6:V[X])≠1 := by
      intro he
      simpa using congrArg (eval 0) he
    have hh : (X^6)^2∣c.S^2-C d*A := by rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    have hl : c.S.map π=(X^6:V[X]).map π*((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X,← mul_assoc];exact hs
    have hc : IsCoprime ((X^6:V[X]).map π) ((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X]
      exact coprime01.pow.mul_right (irreducible_X.coprime_iff_not_dvd.mpr hn).pow_left
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hx hh hl hc
  obtain ⟨⟨L,hL⟩,⟨E,hE⟩⟩ := c.prog.toSix.tail_divisible (show C d∣c.S^2-c.P from ⟨A,hg⟩)
  have htail : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  rw [hL,hE] at htail
  have he : A=c.B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hg,c.prog.quotient,hL,hE]
    ring
  obtain ⟨x,y,hxy,hroot⟩ := c.prog.full.root
  rw [hL,hE] at hroot
  have hxy' := hxy.imp_right (mul_ne_zero hd)
  have hroot' := change_root hroot
  have h8 := natDegree_eq_of_le_of_coeff_ne_zero c.reduce.prog.degB
    (c.reduce.prog.topB.trans_ne one_ne_zero)
  have hT : Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π) :=
    ⟨(htail.cancel hd).map π,by rw [he,Polynomial.map_add,Polynomial.map_mul];rfl,
      reduce_pair hxy' hroot'⟩
  have hA : A.map π≠0 := by simpa using ha.variable_gap 0
  obtain ⟨k,-,hk,hde⟩ := Pair.later hd' hd (hg'.symm.trans hg) hA ha'
  have hd1 : π d=0 := by rw [hde,map_mul,hd0,zero_mul]
  apply Test.no_three ht ht' h3 hs rfl h.octic h8 ha hT
  rcases gain c ht' hS h.octic hd hd1 hθ hd' hde hk hg hj hg0 with h|h
  · exact .inl h
  exact .inr ((relation hxy' hroot' hd' hd0 hj).one (line_j hr hR h) hn)

end MF01.LastGate.ContactLift.Quarter
