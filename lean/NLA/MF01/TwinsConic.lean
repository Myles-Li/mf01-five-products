import NLA.MF01.TwinsSquareOnce

/-! The square column is strictly later than the twenty-first
power, even for blocks whose leading upper error disappears. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

lemma Chart.Layer.nextQ (hl : Chart.Layer z I Z w) (h : Balance z H j) :
    ∃ Q : V[X], I^2-C (z.h^2)*c.B=C z.t*Q ∧ Q.map π=0 := by
  obtain ⟨N,T,hB,hG,he⟩ := h.coupled
  let W : V[X] := X^2*(X-1)^2
  have hw : W.map π=X^2*(X-1)^2 := by
    simp only [W,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_sub,Polynomial.map_one]
  have hw0 : W.map π≠0 := by
    rw [hw];exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (Triple.y_monic _).ne_zero)
  have hb : c.B=W^2+C z.t*N := by rw [hB];unfold W;ring
  have hg : c.B*I+C (z.t^3)*Z-C z.h*W^3=C z.t*T := by
    rw [← hl.quotient,← hG,Chart.diff];unfold W;ring
  obtain ⟨F,hF,hf⟩ := divide_once
    (monic_of_natDegree_le_of_coeff_eq_one 8 c.prog.degB c.prog.topB) z.live hb hg
  apply square_once π z.small hw0 hb hF hf
  rw [hw,h.toInitial.top]
  exact he

lemma Chart.Layer.project_final (hl : Chart.Layer z I Z w)
    (hq : I^2-C (z.h^2)*c.B=C z.t*Q) (i : Row) :
    project c.B (c.L^2) i=z.t^21*project c.B Q i := by
  have he : project c.B (I^2) i=project c.B (C z.t*Q) i := by
    rw [← hq]
    cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul,c.prog.topB] <;> ring
  rw [hl.projectQ,he,Quarter.project_scale,← mul_assoc,← pow_succ]

noncomputable def Chart.J (z : Chart r) := C z.b*f.J

lemma Chart.J_eq (z : Chart r) : c.B^2-c.S=C (z.t^5)*z.J := by
  rw [f.lower,z.lower,map_mul,Chart.J];ring

lemma Chart.Layer.conic (hl : Chart.Layer z I Z w)
    (hq : I^2-C (z.h^2)*c.B=C z.t*Q) :
    ∃ u v : V, (u≠0 ∨ v≠0) ∧ ∀ i : Row,
      project c.B z.J i*u^2-2*project c.B Z i*u*v+project c.B Q i*v^2=0 := by
  obtain ⟨u,v,hn,he⟩ := c.prog.full.root
  refine ⟨u,z.t^8*v,hn.imp_right (mul_ne_zero (pow_ne_zero _ z.live)),?_⟩
  intro i
  have hh := eval_rows he i
  simp only [Quad.atPair,rows,z.J_eq,Quarter.project_scale,hl.projectE,hl.project_final hq] at hh
  apply mul_left_cancel₀ (pow_ne_zero 5 z.live)
  linear_combination hh

end MF01.LastGate.ContactLift.Ends.Twins
