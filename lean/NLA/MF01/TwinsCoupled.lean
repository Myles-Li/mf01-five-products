import NLA.MF01.TwinsBorderRows

/-! The two first corrections cancel in the square of the
complete quotient, including when the top coefficient vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma bothB :
    ∃ N : V[X], c.B=X^4*(X-1)^4+C z.t*N ∧
      N.map π=C ((z.U.map π).coeff 3)*(X^3*(X-1)^4)+C ((z.W.map π).coeff 3)*(X^4*(X-1)^3) := by
  obtain ⟨P,hP,hP0⟩ := fit_cut (n:=3) z.small r.lower.monicP r.lower.degP z.fitU
  obtain ⟨Q,hQ,hQ0⟩ := fit_cut (n:=3) (P:=taylor 1 r.lower.Q) z.small
    (by rw [Monic,leadingCoeff_taylor];exact r.lower.monicQ)
    (by rw [natDegree_taylor,r.lower.degQ]) z.fitW
  obtain ⟨R,hR,hR0⟩ := undo hQ hQ0
  let N := P*(X-1)^4+R*X^4+C z.t*(P*R)+C (z.b*z.t^4)*r.lower.K
  let u := π (z.U.coeff 3)
  let w := π (z.W.coeff 3)
  have hN : N.map π=C u*(X^3*(X-1)^4)+C w*(X^4*(X-1)^3) := by
    simp only [N,u,w,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,hP0,hR0,
      map_mul,map_pow,z.small,zero_pow (by decide : (4:ℕ)≠0),zero_mul,mul_zero,map_zero]
    ring
  refine ⟨N,?_,?_⟩
  · have he := r.lower.product
    rw [hP,hR] at he
    simp only [z.lower,map_mul,map_pow] at he
    simp only [N,map_mul,map_pow]
    linear_combination he
  rw [coeff_map,coeff_map];exact hN

end Chart

variable [CharP (ResidueField V) 13] {z : Chart r} {H j : ResidueField V}

omit [CharP (ResidueField V) 13] in
lemma Balance.coupled (h : Balance z H j) :
    ∃ N T : V[X], c.B=X^4*(X-1)^4+C z.t*N ∧ z.diff=C z.t*T ∧
    2*T.map π=3*C H*(X^2*(X-1)^2)*N.map π := by
  obtain ⟨N,hB,hN⟩ := z.bothB
  obtain ⟨T,hG,hT⟩ := h.correction
  refine ⟨N,T,hB,hG,?_⟩
  have hl := congrArg (C : ResidueField V →+* (ResidueField V)[X]) h.highL
  have hr := congrArg (C : ResidueField V →+* (ResidueField V)[X]) h.highR
  simp only [map_mul,map_ofNat] at hl hr
  rw [hT,hN]
  linear_combination X^5*(X-1)^6*hl+X^6*(X-1)^5*hr

end MF01.LastGate.ContactLift.Ends.Twins
