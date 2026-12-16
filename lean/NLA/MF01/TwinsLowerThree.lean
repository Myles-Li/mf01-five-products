import NLA.MF01.TwinsHighMatch

/-! First variation of the cubic discrepancy in one physical coordinate.
The opposite quartic can be squared before reduction. Its error term
then has order five and drops out. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


section
variable {B S J P Q U W A D K M N : V[X]} {t β : V}

lemma lower_three (ht : t≠0) (hs : π t=0) (hb : π β=0)
    (hp : Fits t 8 P A) (hu : Fits t 4 U D) (hq : t∣Q.coeff 0-1)
    (he : S-P*Q=C (t^10)*K) (hw : W^2-Q=C (β*t^5)*N)
    (hk : B-U*W=C (β*t^5)*M) (hj : B^2-S=C (t^5)*J)
    (h3 : ((D.map π)^2-A.map π).coeff 3=0) :
    AtOrder t (J.coeff 3-(D^2-A).coeff 3) (π (Q.coeff 1)*innerTwo A D) := by
  obtain ⟨F,b₀,hF,hf⟩ := shrink_unit hs hq
  let L := C t*X
  let E := A*Q.comp L+C (t^2)*K.comp L
  let T := D*W.comp L+C (β*t)*M.comp L
  have hE : S.comp (C t*X)=C (t^8)*E := by
    rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp hp]
    unfold E L;simp only [map_pow];ring
  have hT : B.comp (C t*X)=C (t^4)*T := by
    rw [sub_eq_iff_eq_add.mp hk,add_comp,mul_comp,C_comp,mul_comp,fit_comp hu]
    unfold T L;simp only [map_pow,map_mul];ring
  let G := C β*(D^2*C (t^4)*N.comp L+M.comp L*(T+D*W.comp L))-C t*K.comp L
  have hG : G.map π=0 := by
    unfold G
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hb,map_zero,zero_mul,
      Polynomial.map_mul,Polynomial.map_C,hs,map_zero,zero_mul,sub_zero]
  have hW := congrArg (fun X : V[X] => X.comp L) hw
  rw [sub_comp,pow_comp,mul_comp,C_comp,map_mul,map_pow] at hW
  have hA : T^2-E=(D^2-A)+C t*((D^2-A)*F+G) := by
    change Q.comp L=1+C t*F at hF
    unfold G E T
    simp only [map_mul,map_pow]
    linear_combination D^2*hW+(D^2-A)*hF
  have h := lower_coefficients ht (lower_window ht hE hT hj) 3 le_rfl
  rw [Nat.sub_self,pow_zero,one_mul,hA,coeff_add,coeff_C_mul] at h
  refine ⟨((D^2-A)*F+G).coeff 3,by rw [h];ring,?_⟩
  have hl : ((D^2-A)*F+G).map π=((D.map π)^2-A.map π)*C (π b₀)+
      ((D.map π)^2-A.map π)*C (π (Q.coeff 1))*X := by
    rw [Polynomial.map_add,hG,add_zero,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_pow,hf];ring
  rw [← coeff_map,hl,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,h3,innerTwo];ring
end


end MF01.LastGate.ContactLift.Ends.Twins
