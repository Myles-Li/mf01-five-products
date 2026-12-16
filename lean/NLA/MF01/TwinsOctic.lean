import NLA.MF01.TwinsFirst

/-! Compute both the first correction to the global octic and the
trace used by the skew row. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma firstB :
    ∃ N : V[X], c.B=X^4*(X-1)^4+C z.t*N ∧
      X^3*(X-1)^3∣N.map π ∧
      π (N.coeff 7)=(z.U.map π).coeff 3+(z.W.map π).coeff 3 := by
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
  refine ⟨N,?_,?_,?_⟩
  · have he := r.lower.product
    rw [hP,hR] at he
    simp only [z.lower,map_mul,map_pow] at he
    simp only [N,map_mul,map_pow]
    linear_combination he
  · rw [hN];exact ⟨C u*(X-1)+C w*X,by ring⟩
  rw [← coeff_map,hN,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul _ 3 4,
    coeff_X_pow_mul _ 4 3,coeff_map,coeff_map]
  have h3 := ((Triple.y_monic (ResidueField V)).pow 3).coeff_natDegree
  have h4 := ((Triple.y_monic (ResidueField V)).pow 4).coeff_natDegree
  rw [deg_right] at h3 h4
  rw [h3,h4,mul_one,mul_one]

lemma traceB {N : V[X]} (hB : c.B=X^4*(X-1)^4+C z.t*N) :
    c.P.coeff 31= -16+4*z.t*N.coeff 7 := by
  have hJ := coeff_eq_zero_of_natDegree_lt (c.prog.degJ.trans_lt (by decide : 6<15))
  have hG := coeff_eq_zero_of_natDegree_lt (c.prog.degG.trans_lt (by decide : 12<31))
  rw [coeff_sub,sq,(leading_pair c.prog.degB c.prog.degB).2,c.prog.topB] at hJ
  rw [coeff_sub,sq,(leading_pair c.prog.degS c.prog.degS).2,c.prog.topS] at hG
  have he : c.B.coeff 7= -4+z.t*N.coeff 7 := by
    rw [hB,coeff_add,coeff_C_mul,coeff_X_pow_mul _ 4 3,
      show (X-1:V[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  linear_combination -hG-2*hJ+4*he

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
