import NLA.MF01.ContactQuarterPlane

/-! Read the same normalization of the upper gap in the two
row tests and in the endpoint interpolation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Single
variable {F : Type*} [Field F] {A B H N S L E : F[X]} {l e : Vec F[X]} {t : F}

lemma scale_result (h : Columns B H N l e) (hb : B.natDegree=8)
    (ha : Three H N A) (ht : Tail S B A L E) (hr : EitherSide t B E (L^2)) :
    EitherSide t B ((weight B l e).mix e) (((weight B l e).mix l)^2) := by
  obtain ⟨x,y,z,hn,rfl⟩ := ha
  let v : Vec F := ⟨x,y,z⟩
  obtain ⟨hl,he⟩ := (h.combine v).unique hb ht
  have hp : v.dot (l.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : v.dot (e.fmap (Single.low B))=0 := by
    rw [read_low,he,Single.low,ht.skewE,sub_self]
  obtain ⟨t,hv⟩ := v.proportional _ _ hn hp hq
  rw [weight,hv,Vec.mix_mul,Vec.mix_mul,hl,he]
  exact hr.scale t

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma Front.direction {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Front c t) {D : (ResidueField V)[X]} (hs : c.reduce.S=T (ResidueField V)*D)
    (hD : X-1∣D) :
    ∃ A u L E, Active c.reduce.S c.reduce.B D A u ∧
      Tail c.reduce.S c.reduce.B A L E ∧ EitherSide t c.reduce.B E (L^2) := by
  obtain ⟨d',u',A',J,hd',hd0,-,-,hj,-,-,hJ,R,hr,hR⟩ := h.scale
  obtain ⟨hp,hn⟩ := shape_j h.octic hJ hr hR
  obtain ⟨d,u,A,hd,-,hg,hg0⟩ := jet c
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
  have ht : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  rw [hL,hE] at ht
  have he : A=c.B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hg,c.prog.quotient,hL,hE]
    ring
  obtain ⟨x,y,hxy,hroot⟩ := c.prog.full.root
  rw [hL,hE] at hroot
  have hxy' := hxy.imp_right (mul_ne_zero hd)
  have hroot' := change_root hroot
  exact ⟨A.map π,π u,L.map π,E.map π,ha,⟨(ht.cancel hd).map π,
    by rw [he,Polynomial.map_add,Polynomial.map_mul];rfl,reduce_pair hxy' hroot'⟩,
    (relation hxy' hroot' hd' hd0 hj).either hp hn⟩

end MF01.LastGate.ContactLift.Quarter
