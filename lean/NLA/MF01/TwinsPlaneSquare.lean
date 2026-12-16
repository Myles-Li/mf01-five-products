import NLA.MF01.TwinsPlaneQuotient

/-! Normalize the last column at t times any common scale of h and t².
This includes equality of the two orders and cancellation of the top term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

lemma square_split {R : Type*} [CommRing R] [IsDomain R]
    {t h δ k u : R} {B I Q L T F : R[X]} (ht : t≠0)
    (hB : B=L^4+C (t^2)*T) (hI : I=C h*L^2+C (t^2)*F)
    (hs : I^2-C (h^2)*B=C t*Q) (hh : h=δ*k) (hu : t^2=δ*u) :
    Q=C (t*δ)*(2*C k*L^2*F+C u*F^2-C (h*k)*T) := by
  have he := congrArg (C : R →+* R[X]) hu
  rw [hI,hB,hh] at hs
  apply mul_left_cancel₀ (show C t≠0 from fun hz => ht (C_eq_zero.mp hz))
  rw [hh]
  simp only [map_mul,map_pow] at he hs ⊢
  linear_combination -hs+(C t)^2*F^2*he

theorem Recovered.square_at [CharP (ResidueField V) 13]
    (h : Recovered z H j I Z Q w) (hH : H=0) (h4 : (((z.P.map π)^2).coeff 4)≠0)
    {δ k u : V} (hh : z.h=δ*k) (hu : z.t^2=δ*u) :
    ∃ R : V[X], Q=C (z.t*δ)*R ∧
      R.map π=(C (2*π k*(((z.P.map π)^2).coeff 4))*X^2+C (π u*(((z.P.map π)^2).coeff 4)^2))*(X-1)^4 := by
  obtain ⟨l,m,T,g₀,e,d,a⟩ := h.affine hH
  obtain ⟨L,F,hB,hL,hI,hF⟩ := a.correction (h.small_cubic hH h4) (h.left_linear hH h4)
  refine ⟨_,square_split z.live hB hI h.square hh hu,?_⟩
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_ofNat,Polynomial.map_pow,hL,hF,map_mul,map_ofNat,map_pow,a.small,
    zero_mul,map_zero]
  ring

theorem Recovered.square_dominant [CharP (ResidueField V) 13]
    (h : Recovered z H j I Z Q w) (hH : H=0) (h4 : (((z.P.map π)^2).coeff 4)≠0)
    (ht : z.leftTwo≠0) :
    z.h≠0 ∧ ∃ R : V[X], Q=C (z.t*z.h)*R ∧
      R.map π=C (2*(((z.P.map π)^2).coeff 4))*X^2*(X-1)^4 := by
  obtain ⟨hn,u,hu,hu'⟩ := h.dominant hH h4 ht
  obtain ⟨R,hQ,hR⟩ := h.square_at hH h4 (mul_one z.h).symm hu
  rw [map_one,mul_one,hu',zero_mul,map_zero,add_zero] at hR
  exact ⟨hn,R,hQ,hR⟩

end MF01.LastGate.ContactLift.Ends.Twins
