import NLA.MF01.EndsTripleMiss

/-! Keep both actual scales so later local expansions can use
the projected constraints without choosing new normalizations. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

def Constraints (c : IntegralUnit V 12 14) : Prop :=
  ∃ (d b u : V) (A J L E : V[X]), d≠0 ∧ b≠0 ∧ π b=0 ∧
    c.θ=d*u ∧ c.S^2-c.P=C d*A ∧ c.B^2-c.S=C b*J ∧
    c.L=C d*L ∧ c.E=C d*E ∧ A.map π≠0 ∧ J.map π≠0 ∧
    X^6∣A.map π ∧ (X-1)^4∣A.map π+C (π u) ∧
    X^3∣J.map π ∧ (J.map π).natDegree≤6 ∧
    Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π) ∧
    rem8 c.reduce.B (E.map π)=C (π u)*(X^3*v (ResidueField V)) ∧
    ¬axis c.reduce.B ((L.map π)^2) ∧
    (π u=0 ∨ (axis c.reduce.B (J.map π) ∧ ¬(X-1)^2∣J.map π))

theorem actual {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Earliest c t) (ht : 1+t=0) (hs : c.reduce.S=Quarter.oct t^2) :
    Constraints c := by
  have hb : c.reduce.B=oct (ResidueField V) := by
    rw [h.octic,Quarter.oct,oct,show t= -1 by linear_combination ht,map_neg,map_one];ring
  have heS : c.reduce.S=X^6*(X-1)^10 := by
    rw [hs,← h.octic,hb,oct];ring
  have hS : c.reduce.S=T (ResidueField V)*(X-1)^3 := by rw [heS,T];ring
  obtain ⟨b,-,-,J,hb0,hb1,-,-,hj,-,-,hn,hdeg,hl⟩ := h.scale
  have hjx := (hl.resolve_left (by rintro ⟨h0,-⟩;simp [h0] at ht)).2
  obtain ⟨d,u,A,hd,hθ,hg,hg0⟩ := jet c
  have hA : A.map π≠0 := by simpa using hg0.nonconstant c.reduce.prog.degS c.reduce.prog.topS hS 0
  have hx : X^6∣A.map π := by
    have hi : (X^6:V[X])≠1 := by intro e;simpa using congrArg (eval 0) e
    have hh : (X^6)^2∣c.S^2-C d*A := by rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    have hl : c.S.map π=(X^6:V[X]).map π*(X-1)^10 := by
      rw [Polynomial.map_pow,Polynomial.map_X];exact heS
    have hc : IsCoprime ((X^6:V[X]).map π) ((X-1)^10) := by
      rw [Polynomial.map_pow,Polynomial.map_X];exact coprime01.pow
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hi hh hl hc
  have hy : (X-1)^4∣A.map π+C (π u) := by
    obtain ⟨z,hz⟩ := hg0.at_one (i:=3) (by decide) le_rfl hS
      (U:=1) (by rw [mul_one]) (by simp)
    apply (dvd_sub_left (show (X-1)^4∣C z*(X-1)^(2*3+1)*(X^6*1)^2 from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) _)).mp
    exact hz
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
  have hT : Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π) :=
    ⟨(ht.cancel hd).map π,by rw [he,Polynomial.map_add,Polynomial.map_mul];rfl,
      reduce_pair hxy' hroot'⟩
  exact ⟨d,b,u,A,J,L,E,hd,hb0,hb1,hθ,hg,hj,hL,hE,hA,hn,hx,hy,hjx,hdeg,hT,
    remainder hb hT hx hy,restrict hb hT hA hx hy hn hdeg hjx
      (Quarter.relation hxy' hroot' hb0 hb1 hj)⟩

end MF01.LastGate.ContactLift.Ends.Triple
