import NLA.MF01.TwinsSixthExact

/-! Keep one correction in both global factors. The constant and linear
parts of the opposite quartic enter with a common multiplier of four
in the top square. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}

structure Variation (t : V) (A D P U : V[X]) (s d : ResidueField V) : Prop where
  top : ∃ N : V[X], A^2=P^2+C t*N ∧
    N.map π=4*(P.map π)^2*(C d+C s*X)
  bot : ∃ M : V[X], D=U+C t*M ∧ M.map π=U.map π*(C d+C s*X)

lemma contact_variation {β : V} (hs : π t=0) (hb : π β=0)
    (hp : Fits t 8 T P) (hu : Fits t 4 L U) {q : V} (hq : W.coeff 0-1=t*q)
    (he : S-T*Q=C (t^10)*K) (hw : W^2-Q=C (β*t^5)*N)
    (hk : B-L*W=C (β*t^5)*M) :
    ∃ A D : V[X], S.comp (C t*X)=C (t^8)*A ∧ B.comp (C t*X)=C (t^4)*D ∧
      Variation t A D P U (π (W.coeff 1)) (π q) := by
  obtain ⟨G,hG,hg⟩ := shrink_first hs W
  let F := C q+G
  have hF : W.comp (C t*X)=1+C t*F := by
    rw [hG,sub_eq_iff_eq_add.mp hq,map_add,map_mul,map_one];unfold F;ring
  have hf : F.map π=C (π q)+C (π (W.coeff 1))*X := by
    unfold F;rw [Polynomial.map_add,Polynomial.map_C,hg]
  let Y := C t*X
  let E := P*(2*F+C t*F^2-C β*C (t^4)*N.comp Y)+C t*K.comp Y
  let R := U*F+C β*M.comp Y
  refine ⟨P+C t*E,U+C t*R,?_,?_,⟨(2*P+C t*E)*E,?_,?_⟩,⟨R,rfl,?_⟩⟩
  · have hW := congrArg (fun G : V[X] => G.comp (C t*X)) hw
    rw [sub_comp,pow_comp,mul_comp,C_comp,hF] at hW
    rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp hp]
    unfold E Y
    simp only [map_pow,map_mul] at hW ⊢
    linear_combination -C t^8*P*hW
  · rw [sub_eq_iff_eq_add.mp hk,add_comp,mul_comp,C_comp,mul_comp,fit_comp hu,hF]
    unfold R Y;simp only [map_pow,map_mul];ring
  · ring
  · simp only [E,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_sub,
      Polynomial.map_add,Polynomial.map_ofNat,hs,hb,map_zero,hf];ring
  unfold R;rw [Polynomial.map_add,Polynomial.map_mul,hf,Polynomial.map_mul,Polynomial.map_C,
    hb,map_zero,zero_mul,add_zero]

end MF01.LastGate.ContactLift.Ends.Twins
