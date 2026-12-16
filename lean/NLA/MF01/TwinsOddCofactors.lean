import NLA.MF01.TwinsSharedOrders

/-! Eliminate the two odd unknowns before dividing. The compatibility
identity remains necessary even when the determinant vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

section
variable {R : Type*} [CommRing R]

noncomputable def responseDet (P U : R[X]) :=
    2*(oddJ5 P U*odd77 P-oddJ7 P U*odd75 P)
noncomputable def minor5 (P U : R[X]) (D T : R) :=
    2*odd77 P*D-oddJ7 P U*T
noncomputable def minor7 (P U : R[X]) (D T : R) :=
    oddJ5 P U*T-2*odd75 P*D
noncomputable def obstruction (P U : R[X]) (D T O : R) :=
    8*odd55 P*minor5 P U D T+response7 P*minor7 P U D T-2*O*responseDet P U
end

variable {P U : V[X]} {t : V} {D T O : ResidueField V}

structure Cofactors (t : V) (P U : V[X]) (D T O : ResidueField V) : Prop where
  five : AtOrder t (responseDet P U*P.coeff 5) (minor5 (P.map π) (U.map π) D T)
  seven : AtOrder t (responseDet P U*P.coeff 7) (minor7 (P.map π) (U.map π) D T)
  compatible : obstruction (P.map π) (U.map π) D T O=0

lemma map_response_det (P U : V[X]) :
    π (responseDet P U)=responseDet (P.map π) (U.map π) := by
  simp only [responseDet,oddJ5,oddJ7,odd77,odd75,map_mul,map_add,map_sub,map_pow,
    map_ofNat,coeff_map]

lemma odd_cofactors (ht : t≠0)
    (h7 : (P^2).coeff 7=2*(odd75 P*P.coeff 5+odd77 P*P.coeff 7))
    (h3 : (U^2-P).coeff 3=oddJ5 P U*P.coeff 5+oddJ7 P U*P.coeff 7)
    (h5 : 2*oddResponse P U=8*odd55 P*P.coeff 5+response7 P*P.coeff 7)
    (hd : AtOrder t ((U^2-P).coeff 3) D) (ha : AtOrder t ((P^2).coeff 7) T)
    (ho : AtOrder t (oddResponse P U) O) : Cofactors t P U D T O := by
  obtain ⟨m,hm,hm'⟩ := hd
  obtain ⟨n,hn,hn'⟩ := ha
  obtain ⟨o,hO,hO'⟩ := ho
  have hx : responseDet P U*P.coeff 5=t*minor5 P U m n := by
    unfold responseDet minor5
    rw [hm] at h3
    rw [hn] at h7
    linear_combination -2*odd77 P*h3+oddJ7 P U*h7
  have hy : responseDet P U*P.coeff 7=t*minor7 P U m n := by
    unfold responseDet minor7
    rw [hm] at h3
    rw [hn] at h7
    linear_combination 2*odd75 P*h3-oddJ5 P U*h7
  have hu : π (minor5 P U m n)=minor5 (P.map π) (U.map π) D T := by
    simp only [minor5,oddJ7,odd77,map_add,map_mul,map_sub,map_pow,map_ofNat,hm',hn',coeff_map]
  have hv : π (minor7 P U m n)=minor7 (P.map π) (U.map π) D T := by
    simp only [minor7,oddJ5,odd75,map_add,map_mul,map_sub,map_pow,map_ofNat,hm',hn',coeff_map]
  refine ⟨⟨_,hx,hu⟩,⟨_,hy,hv⟩,?_⟩
  have he : obstruction P U m n o=0 := by
    apply mul_left_cancel₀ ht
    unfold obstruction
    rw [hO] at h5
    linear_combination -8*odd55 P*hx-response7 P*hy-responseDet P U*h5
  have hh := congrArg π he
  simp only [obstruction,map_add,map_sub,map_mul,map_ofNat,hO',hu,hv,map_response_det,map_zero] at hh
  unfold obstruction
  simpa only [odd55,response7,odd57,map_add,map_sub,map_mul,map_pow,map_ofNat,← coeff_map,
    Polynomial.map_pow] using hh

lemma LeftOrders.cofactors [CharP (ResidueField V) 13]
    (a : LeftOrders z H Q b) (h : Initial z H 0) :
    Cofactors z.t z.P z.U (4*z.leftTwo-12*b^3) (10*H)
      (b^6-oddOffset H (z.P.map π) (z.U.map π)) := by
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  have h7 := (odd_system z.fitP.degree z.fitP.top h9 h11).2
  have h3 := odd_lower (unit_two V (by decide : 2<13)) z.fitP.degree z.fitP.top h11
    z.fitU.degree z.fitU.top z.stepL
  have h5 := odd_linear z.fitP.degree z.fitP.top z.fitU.degree z.fitU.top z.stepL h9 h11
  exact odd_cofactors z.live h7 h3 h5 a.lower (by rw [mul_comm];exact h.nextL) a.upper

end MF01.LastGate.ContactLift.Ends.Twins
