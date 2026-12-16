import NLA.MF01.TwinsLocalMod

/-! Keep two more orders in the congruence for the global error.
The transfer uses only the link equations, in either orientation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [CommRing R] [IsDomain R]
variable {U W B P Q S L D M N K T A F J I E Z : R[X]} {d b a t : R}

lemma transfer_eq (hd : d≠0) (he : S^2-L*D=C d*F)
    (hp : P^2-L=C d*T) (hq : Q^2-D=C d*A) (hs : S-P*Q=C d*K) :
    F=T*D+P*(P*A+2*Q*K)+C d*K^2 := by
  apply mul_left_cancel₀ (show C d≠0 by exact C_ne_zero.mpr hd)
  linear_combination -he+D*hp+P^2*hq+(S+P*Q+C d*K)*hs

omit [IsDomain R] in
lemma transfer_cut (hd : d=a*t^10)
    (hb : B-U*W=C (b*t^5)*N) (hu : U^2-P=C (b*t^5)*M)
    (he : B*I+E+J=C a*(T*D+P*F+C d*K^2))
    (hr : (C a*T)%ₘU=C (t^3)*Z) :
    ∃ Y : R[X], U∣E+J-C (t^3)*(Z*D)-C (t^5)*Y := by
  let Y := C a^2*C (t^5)*K^2-C b*M*C a*F-C b*N*I
  have hh := modByMonic_add_div (C a*T) U
  rw [hr] at hh
  rw [map_mul] at hb hu
  rw [hd,map_mul,show (10:ℕ)=5+5 by decide,pow_add,map_mul] at he
  refine ⟨Y,(C a*T/ₘU)*D+U*C a*F-W*I,?_⟩
  unfold Y
  linear_combination he-D*hh-C a*F*hu-I*hb

end MF01.LastGate.ContactLift.Ends.Twins
