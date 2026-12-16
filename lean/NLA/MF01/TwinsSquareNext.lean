import NLA.MF01.TwinsHighRows

/-! The square column's first correction. This is independent
of the middle column's still unknown first correction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t v : V} {B N L : V[X]} {x : ResidueField V}

lemma square_difference [CharP (ResidueField V) 13] (ht : π t=0)
    (hb : B=X^4*(X-1)^4+C t*N) (hn : N.map π=C (10*x)*(X^4*(X-1)^3))
    (hd : L.natDegree≤4) (hs : 2*L.coeff 3=B.coeff 7*L.coeff 4)
    (h4 : π (L.coeff 4)=4*x^12) (h2 : π (L.coeff 2)=20*x^12)
    (he : (taylor 1 L).coeff 1=t*v) (hv : π v=0) :
    NextEntry t (project B (L^2)) (12*x^25) := by
  let k := L.coeff 4
  let F := 2*k*v+k*N.coeff 7*L.coeff 2+
    k^2*(t*N.coeff 7^2-11*N.coeff 7-N.coeff 5-4*N.coeff 6)
  refine ⟨F,?_,?_⟩
  · obtain ⟨hb7,hb6,hb5⟩ := left_binomial (R:=V)
    rw [testRow,derivative_test hd hs,he,hb]
    simp only [coeff_add,coeff_C_mul,hb7,hb6,hb5]
    unfold F k;ring
  obtain ⟨hn7,hn6,hn5⟩ := correction_three (10*x)
  rw [← hn] at hn7 hn6 hn5
  rw [coeff_map] at hn7 hn6 hn5
  simp only [F,k,map_add,map_mul,map_sub,map_pow,map_ofNat,hv,ht,h4,h2,hn7,hn6,hn5]
  linear_combination 36*x^25*(Outer.thirteen (R:=ResidueField V))

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

variable {a β η : V} [CharP (ResidueField V) 13]

theorem Single.square_next (s : Single z j I w x L) (h : LastTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) :
    NextEntry z.t (project c.B (L^2)) (12*x^25) := by
  obtain ⟨N,hb,hn⟩ := s.correction
  obtain ⟨hd,hs,h4,h2⟩ := s.headL h
  obtain ⟨_,_,_,he,_,hv⟩ := s.right_terms h d hj
  exact square_difference z.small hb hn hd hs h4 h2 he hv

theorem Single.middle_test (s : Single z j I w x L) (h : LastTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ¬NextEntry z.t (project c.B Z) (x^14) := by
  intro he
  exact h.test hj h4 x L s ⟨he,s.square_next h d hj⟩

end MF01.LastGate.ContactLift.Ends.Twins
