import NLA.MF01.CrossLiftQuad

/-! Eliminate the common direction (α,β) projectively, including the
    cases in which one of the two linear tests vanishes identically. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {z α β : F} {B T J D : F[X]}

structure Obstruct (b m : ℕ → F) (p q : Packet F) : Prop where
  dep : det p q=0
  first : quad b m (one p q)=(0,0)
  second : quad b m (two p q)=(0,0)

lemma obstruct {b m : ℕ → F} {p q : Packet F}
    (hn : α≠0 ∨ β≠0) (hc : comb α β p q=actual T) (hq : quad b m (actual T)=(0,0)) :
    Obstruct b m p q := by
  have h1 : α*p.first=β*q.first := sub_eq_zero.mp (congrArg Packet.first hc)
  have h2 : α*p.second=β*q.second := sub_eq_zero.mp (congrArg Packet.second hc)
  rw [← hc] at hq
  refine ⟨?_,Packet.row hn h1 hq,Packet.row hn h2 hq⟩
  unfold det
  rcases hn with ha|hb
  · apply mul_left_cancel₀ ha
    linear_combination q.second*h1-q.first*h2
  apply mul_left_cancel₀ hb
  linear_combination p.second*h1-p.first*h2

noncomputable def wt (x : F) : F[X] :=
  C (x^5)*X^2-C (6*x^4)*X^4+C (22*x^3)*X^6-C (55*x^2)*X^8+
    C (99*x)*X^10-C 132*X^12

lemma wt_pascal (z : F) : pascal z=C (z^14)*wt (z^2) := by
  simp only [pascal,wt,map_mul,map_pow]
  ring

theorem Necessary.obstruct (h : Necessary z D B α β T J) (hz : z≠0)
    (hd : D.natDegree≤3) (hb : B.natDegree≤8) (ht : B.coeff 8=1) :
    Obstruct B.coeff (D^2).coeff (read B.coeff (D^11).coeff)
      (read B.coeff (wt (z^2)*D^2).coeff) := by
  apply CrossLift.obstruct (h.nonzero.imp_right (fun he => mul_ne_zero he (pow_ne_zero 14 hz)))
    _ (quad_actual B h.tests.zero h.tests.degT hd h.parallel)
  rw [← read_comb,← h.tests.packet hb ht]
  congr 1
  funext i
  rw [columns,wt_pascal,coeff_sub,coeff_C_mul,coeff_C_mul, mul_assoc (C (z^14)),
    coeff_C_mul,mul_assoc]

end MF01.LastGate.CrossLift
