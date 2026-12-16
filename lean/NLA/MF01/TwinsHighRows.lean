import NLA.MF01.TwinsDerivativeTest

/-! Read the unshifted low coefficients of the reduced quotient
and the exact correction to the high rows of the octic. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma left_binomial :
    ((X^4*(X-1)^4:R[X]).coeff 7= -4 ∧
      (X^4*(X-1)^4:R[X]).coeff 6=6 ∧ (X^4*(X-1)^4:R[X]).coeff 5= -4) := by
  rw [coeff_X_pow_mul _ 4 3,coeff_X_pow_mul _ 4 2,coeff_X_pow_mul _ 4 1,
    show (X-1:R[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [coeff_X_add_C_pow]
  norm_num [Nat.choose]

lemma correction_three (a : R) :
    let N := C a*(X^4*(X-1)^3)
    N.coeff 7=a ∧ N.coeff 6= -3*a ∧ N.coeff 5=3*a := by
  simp only [coeff_C_mul,coeff_X_pow_mul _ 4 3,coeff_X_pow_mul _ 4 2,coeff_X_pow_mul _ 4 1]
  rw [show (X-1:R[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

lemma lead_two (a b : R) :
    let L := C a*(X^2*(X-1)^2+4*X*(X-1))+C b*(1-X)
    L.coeff 4=a ∧ L.coeff 2=5*a := by
  have he : C a*(X^2*(X-1)^2+4*X*(X-1))+C b*(1-X)=
      C a*X^4+C (-2*a)*X^3+C (5*a)*X^2+C (-4*a-b)*X+C b := by
    simp only [map_sub,map_neg,map_ofNat,map_mul];ring
  simp only [he,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}

lemma Single.headL (s : Single z j I w x L) (h : LastTest z H j I Z Q w) :
    L.natDegree≤4 ∧ 2*L.coeff 3=c.B.coeff 7*L.coeff 4 ∧
    π (L.coeff 4)=4*x^12 ∧ π (L.coeff 2)=20*x^12 := by
  have hd := h.full.cap
  have he := h.full.head
  have ht := pow_ne_zero 2 z.live
  rw [s.data.divide,natDegree_C_mul ht] at hd
  rw [s.data.divide,coeff_C_mul,coeff_C_mul] at he
  obtain ⟨h4,h2⟩ := lead_two (4*x^12) (((z.P.map π)^2).coeff 4)
  refine ⟨hd,?_,by rw [← coeff_map,s.data.leading,h4],by rw [← coeff_map,s.data.leading,h2];ring⟩
  apply mul_left_cancel₀ ht
  linear_combination he.2-c.B.coeff 7*he.1

end MF01.LastGate.ContactLift.Ends.Twins
