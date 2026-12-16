import NLA.MF01.TwinsOddDet

/-! Both surviving even inputs have exactly the same relation between
their cubic correction and their quadratic term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] [CharP F 13] {b d : F} {P U : F[X]}

lemma Read.even_relation (h : Read P U (four 0 b 0 d) 0 0)
    (hd : d≠0) (hb : b=0 ∨ d=6*b^2) :
    oddDet P≠0 ∧ 2*oddDet P*(5*(U^2-P).coeff 2)=oddNum P U*(-3*(P^2).coeff 4) := by
  rcases hb with rfl|rfl
  · obtain ⟨e1,e2,_,e4⟩ := h.even_zero
    rw [e1,e2,e4]
    have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
    exact ⟨mul_ne_zero h4 (pow_ne_zero _ hd),by ring⟩
  have hn : b≠0 := fun hz => hd (by rw [hz];ring)
  have h5 : (5:F)≠0 := by
    exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  obtain ⟨e1,e2,e3,e4⟩ := h.even_six
  rw [e1,e2,e3,e4]
  refine ⟨mul_ne_zero h5 (pow_ne_zero _ hn),?_⟩
  linear_combination 51*b^11*(Outer.thirteen (R:=F))

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma AtOrder.solve_linear {ℓ a b c x y z : V} {m n : ResidueField V}
    (ha : π a≠0) (he : a*z=b*x+c*y) (hx : AtOrder ℓ x m) (hy : AtOrder ℓ y 0)
    (hr : π a*n=π b*m) : AtOrder ℓ z n := by
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp ha).exists_right_inv
  obtain ⟨p,hp,hp'⟩ := hx
  obtain ⟨q,hq,hq'⟩ := hy
  refine ⟨v*(b*p+c*q),?_,?_⟩
  · rw [hp,hq] at he
    linear_combination v*he-z*hv
  apply mul_left_cancel₀ ha
  rw [← map_mul,← mul_assoc,hv,one_mul,map_add,map_mul,hp',map_mul,hq',mul_zero,add_zero,hr]

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}

variable [CharP (ResidueField V) 13]

theorem Rezoom.left_cubic (a : Rezoom z I s v m p q P U) (h : Silent z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    AtOrder (s^3*m) ((z.U^2-z.P).coeff 3) (5*π p*((z.U.map π)^2-z.P.map π).coeff 2) := by
  obtain ⟨_,_,b,d,hd,hb,hr⟩ := h.even_form hH h4
  obtain ⟨hD,hE⟩ := hr.even_relation hd hb
  obtain ⟨hx,hy⟩ := a.odd_rows h.toMeasured
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  have hj := odd_lower (unit_two V (by decide : 2<13)) z.fitP.degree z.fitP.top h11
    z.fitU.degree z.fitU.top z.stepL
  have he : π (oddDet z.P)=oddDet (z.P.map π) := by
    simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  have hn : π (oddNum z.P z.U)=oddNum (z.P.map π) (z.U.map π) := by
    simp only [oddNum,oddJ5,oddJ7,odd77,odd75,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
  refine AtOrder.solve_linear ?_ (odd_identity e5 e7 hj) hx hy ?_
  · rw [map_mul,map_ofNat,he];exact mul_ne_zero two_unit13 hD
  rw [map_mul,map_ofNat,he,hn]
  linear_combination π p*hE

end MF01.LastGate.ContactLift.Ends.Twins
