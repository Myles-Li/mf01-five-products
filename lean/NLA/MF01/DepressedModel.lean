import NLA.MF01.LastLinear

/-! Common centered data. The two translated endpoint factors are kept
    explicitly, and the projective last root is retained over the same field. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F]

noncomputable def pair (h d : F) :=
  (1+C (h^13)*X^13)*(1+C ((h-d)^13)*X^13)

noncomputable def half (h d : F) := (d-2*h)^13/2

/-- Independent of the original pair of contact orders and its witnesses. -/
structure Data (U W A G : F[X]) (θ lam : F) : Prop where
  u : U.coeff 0=1
  next : U.coeff 1=0
  deg : U.natDegree≤6
  ends : ∃ h d : F, A=pair h d ∧ lam=half h d
  flow : ContactFlow U W A (C θ+G*X)
  ninth : (U^10).coeff 9=0
  c17 : (U^7).coeff 17=lam*(U^7).coeff 4
  c18 : (U^7).coeff 18=lam*(U^7).coeff 5
  c19 : (U^7).coeff 19=lam*(U^7).coeff 6-θ/2
  quotient : (G*U^3).coeff 5=0
  small : X^13∣W-U^7
  rows : ∃ P S B L E : F[X], FullRows P S B L E ∧
    reflect 32 P=A*U+C θ*X^19 ∧ reflect 16 S=W ∧ reflect 12 (S^2-P)=G

lemma pair_start (h d : F) : (pair h d).coeff 0=1 := by
  simp [pair,coeff_zero_eq_eval_zero]

variable [CharP F 13]

lemma pair_flat (h d : F) : derivative (pair h d)=0 := by
  simp only [pair,derivative_mul,map_add,derivative_C,derivative_one,derivative_X_pow,
    CharP.cast_eq_zero F 13,map_zero,zero_mul,mul_zero,add_zero]

lemma pair_expansion (h d : F) :
    pair h d=1-C ((d-2*h)^13)*X^13+C (h^13*(h-d)^13)*X^26 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hh : (d-2*h)^13=d^13-(h^13+h^13) := by
    rw [two_mul,sub_pow_char (p:=13),add_pow_char _ _ 13]
  rw [pair,hh,sub_pow_char (p:=13),map_mul,map_sub,map_sub,map_add]
  ring

omit [CharP F 13] in
lemma half_eq {U : F[X]} (hn : U.coeff 1=0) (h d : F) :
    halfLift U (d-2*h)=half h d := by
  simp [halfLift,half,hn]

end MF01.LastGate.Depressed
