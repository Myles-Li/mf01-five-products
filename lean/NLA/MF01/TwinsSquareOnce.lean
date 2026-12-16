import NLA.MF01.TwinsCoupled

/-! Lift the first correction through division by the monic octic.
The proof is independent of any ramification or unit condition on h. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [CommRing R] [IsDomain R]
variable {B W T I N F Z : R[X]} {h t : R}

lemma divide_once (hb : B.Monic) (ht : t≠0) (hx : B=W^2+C t*N)
    (hg : B*I+C (t^3)*Z-C h*W^3=C t*T) :
    ∃ F : R[X], I=C h*W+C t*F ∧ B*F=T-C h*W*N-C (t^2)*Z := by
  have he : B*(I-C h*W)=C t*(T-C h*W*N-C (t^2)*Z) := by
    simp only [map_pow] at hg ⊢
    linear_combination hg-C h*W*hx
  obtain ⟨F,hF⟩ := cancel_scalar ht hb (show B∣C t*(T-C h*W*N-C (t^2)*Z)
    from ⟨I-C h*W,he.symm⟩)
  refine ⟨F,?_,hF.symm⟩
  rw [hF] at he
  apply mul_left_cancel₀ hb.ne_zero
  linear_combination he

omit [IsDomain R] in
lemma square_once {K : Type*} [Field K] (m : R →+* K) (ht : m t=0) (hw : W.map m≠0)
    (hx : B=W^2+C t*N) (hi : I=C h*W+C t*F)
    (hf : B*F=T-C h*W*N-C (t^2)*Z)
    (hh : 2*T.map m=3*C (m h)*W.map m*N.map m) :
    ∃ Q : R[X], I^2-C (h^2)*B=C t*Q ∧ Q.map m=0 := by
  have he := congrArg (Polynomial.map m) hf
  rw [hx] at he
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_C,ht,map_pow,map_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0),
    sub_zero] at he
  have hz : 2*W.map m*F.map m-C (m h)*N.map m=0 := by
    apply mul_left_cancel₀ hw
    linear_combination 2*he+hh
  refine ⟨C h*(2*W*F-C h*N)+C t*F^2,?_,?_⟩
  · rw [hi,hx,map_pow];ring
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_C,Polynomial.map_ofNat,ht,hz,map_zero,mul_zero,zero_mul,add_zero]

end MF01.LastGate.ContactLift.Ends.Twins
