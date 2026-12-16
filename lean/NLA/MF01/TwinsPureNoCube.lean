import NLA.MF01.TwinsInnerRaw

/-! The boundary t comparable with s³ violates the determinant:
the sixth power forced by the conic is incompatible with the ninth. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13]

lemma ShortTwo.boundary_two (a : ShortTwo P U x (-4*x^2)) :
    (U^2-P).coeff 2=x^6 := by
  obtain ⟨_,_,h2,_,_,_,_,_,u0,u1,u2,_⟩ := a.raw
  rw [low_two_entry,h2,u0,u1,u2]
  linear_combination 3984*x^6*(Outer.thirteen (R:=F))

lemma boundary_conflict {v d : F} (hv : v≠0) (hd : d≠0)
    (h6 : x^6=10*(v^2*d^2)) (h9 : 5*x^9= -16*v^3*d^3) : False := by
  have h5 : (5:F)≠0 := by
    exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  apply mul_ne_zero h5 (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hd)))
  linear_combination (5*x^9-16*v^3*d^3)*h9-
    25*(x^12+10*v^2*d^2*x^6+100*v^4*d^4)*h6-1903*v^6*d^6*(Outer.thirteen (R:=F))

section
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem OuterPair.small_cube (o : OuterPair z I Q s v m p q P U d)
    (h : Depth z H j I Z Q w) : π v=0 := by
  by_contra hv
  have n := o.narrow
  have h7 := n.value
  rw [o.input.input.even_zero.2.2.1] at h7
  have hn : ((P.map π)^2).coeff 7≠0 := by
    rw [h7,show (8:ResidueField V)=2^3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_unit13) (pow_ne_zero _ hv))
      (mul_ne_zero (pow_ne_zero _ two_unit13) (pow_ne_zero _ o.input.liveD))
  have hs : ((U.map π)^2-P.map π).natDegree≤3 := by
    rw [← Polynomial.map_pow,← Polynomial.map_sub];exact natDegree_map_le.trans n.step
  obtain ⟨x,hr,hx⟩ := short_boundary (natDegree_map_le.trans n.octic.degree)
    (by rw [coeff_map,n.octic.top,map_one]) (natDegree_map_le.trans n.quartic.degree)
    (by rw [coeff_map,n.quartic.top,map_one]) hs (fun i hi hj => by
      rw [← Polynomial.map_pow,coeff_map,n.vanish i hi hj,map_zero]) hn o.zero
  exact boundary_conflict hv o.input.liveD
    (hr.boundary_two.symm.trans (o.cubic_case h hv)) (by rw [← hx,h7];ring)

end

end MF01.LastGate.ContactLift.Ends.Twins
