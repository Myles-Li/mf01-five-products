import NLA.MF01.LastRegular

open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]
open Relations

def triTests (b c d l t : F) : Prop :=
  let P := input3 b c d
  t≠0 ∧ delta b 1≠0 ∧ quadD b c d=0 ∧
    (P^7).coeff 17=l*(P^7).coeff 4 ∧
    (P^7).coeff 18=l*(P^7).coeff 5 ∧
    (P^7).coeff 19=l*(P^7).coeff 6-t/2 ∧
    6*(P^5).coeff 20+7*(P^5).coeff 19+b*(P^5).coeff 18=0

omit [CharP F 13] in
lemma Coupled.one {P U : F[X]} {w : F} (hc : Coupled P U w 1) (n i : ℕ) :
    (P^n).coeff i*w^i=(U^n).coeff i := by simpa only [one_pow,one_mul] using hc.powers n i

theorem Depressed.Data.normalized {U W A G : F[X]} {θ l : F} (h : Depressed.Data U W A G θ l)
    (ht : θ≠0) :
    let w := G.coeff 0/θ
    let b := U.coeff 2/w^2
    let c := U.coeff 3/w^3
    let d := U.coeff 4/w^4
    w≠0 ∧ Coupled (input3 b c d) U w 1 ∧ triTests b c d (l/w^13) (θ/w^19) := by
  let w := G.coeff 0/θ
  obtain ⟨hw,hd,h9,hc⟩ := h.compress ht
  change w≠0 at hw
  have hl : l/w^13*w^13=l := div_mul_cancel₀ _ (pow_ne_zero _ hw)
  have hv : θ/w^19*w^19=θ := div_mul_cancel₀ _ (pow_ne_zero _ hw)
  have hb : U.coeff 2/w^2*w^2=U.coeff 2 := div_mul_cancel₀ _ (pow_ne_zero _ hw)
  have hw' : w*θ=G.coeff 0 := div_mul_cancel₀ _ ht
  let b := U.coeff 2/w^2
  let c := U.coeff 3/w^3
  let d := U.coeff 4/w^4
  let P := input3 b c d
  change Coupled P U w 1 at hc
  refine ⟨hw,hc,div_ne_zero ht (pow_ne_zero _ hw),hd,h9,?_,?_,?_,?_⟩
  · change (P^7).coeff 17=l/w^13*(P^7).coeff 4
    apply mul_right_cancel₀ (pow_ne_zero 17 hw)
    rw [hc.one,h.c17,show 17=13+4 by decide,pow_add,mul_mul_mul_comm,hl,hc.one]
  · change (P^7).coeff 18=l/w^13*(P^7).coeff 5
    apply mul_right_cancel₀ (pow_ne_zero 18 hw)
    rw [hc.one,h.c18,show 18=13+5 by decide,pow_add,mul_mul_mul_comm,hl,hc.one]
  · change (P^7).coeff 19=l/w^13*(P^7).coeff 6-θ/w^19/2
    apply mul_right_cancel₀ (pow_ne_zero 19 hw)
    rw [hc.one,h.c19,sub_mul,show θ/w^19/2*w^19=θ/2 by rw [div_mul_eq_mul_div,hv],show 19=13+6 by decide,pow_add,
      mul_mul_mul_comm,hl,hc.one]
  change 6*(P^5).coeff 20+7*(P^5).coeff 19+U.coeff 2/w^2*(P^5).coeff 18=0
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 20 hw) ht)
  have he := h.gap20
  rw [← hc.one 5 20,← hc.one 5 19,← hc.one 5 18,← hw',← hb] at he
  linear_combination he

end MF01.LastGate
