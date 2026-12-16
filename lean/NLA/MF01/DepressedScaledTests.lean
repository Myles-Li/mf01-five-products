import NLA.MF01.DepressedScaledResultant

/-! The scalar system in normalized coordinates, with both extra tests. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

def scaledTests (b c d l t : F) : Prop :=
  triTests b c d l t ∧
  (input3 b c d ^ 7).coeff 20=l*(input3 b c d ^ 7).coeff 7-t/2 ∧
  Depressed.Extra.R (input3 b c d) l=0

theorem Depressed.Data.scaled {U W A G : F[X]} {θ l : F} (h : Depressed.Data U W A G θ l)
    (ht : θ≠0) :
    let w := G.coeff 0/θ
    let b := U.coeff 2/w^2
    let c := U.coeff 3/w^3
    let d := U.coeff 4/w^4
    w≠0 ∧ Coupled (input3 b c d) U w 1 ∧ scaledTests b c d (l/w^13) (θ/w^19) := by
  obtain ⟨hw,hc,htri⟩ := h.normalized ht
  let w := G.coeff 0/θ
  let P := input3 (U.coeff 2/w^2) (U.coeff 3/w^3) (U.coeff 4/w^4)
  change Coupled P U w 1 at hc
  change w≠0 at hw
  refine ⟨hw,hc,htri,?_,?_⟩
  · change (P^7).coeff 20=l/w^13*(P^7).coeff 7-θ/w^19/2
    have hl : l/w^13*w^13=l := div_mul_cancel₀ _ (pow_ne_zero _ hw)
    have hv : θ/w^19/2*w^20=G.coeff 0/2 := by
      have hz : θ*w=G.coeff 0 := mul_div_cancel₀ _ ht
      rw [div_mul_eq_mul_div,pow_succ w 19,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hw),hz]
    apply mul_right_cancel₀ (pow_ne_zero 20 hw)
    rw [hc.one,h.c20,sub_mul,hv,Depressed.Extra.weighted_mul hl (hc.one 7 7)
      (by decide : 20=13+7)]
  change Depressed.Extra.R P (l/w^13)=0
  apply mul_right_cancel₀ (pow_ne_zero 112 hw)
  rw [Depressed.Extra.scale_R hc hw,h.resultant,zero_mul]

end MF01.LastGate
