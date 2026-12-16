import NLA.MF01.CrossLiftRepNo

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {F : Type*} [Field F] [CharP F 13]
  {z α β : F} {D S B L E T J : F[X]}

theorem Face.disc_ne (h : Face z D S B L E) (hg : Necessary z D B α β T J)
    (hc : D.coeff 0≠0) : disc (D.coeff 2) (D.coeff 1) (D.coeff 0)≠0 := by
  intro hh
  obtain ⟨u,v,hd,he⟩ := repeated_shape h.monic h.degree hh
  rw [he] at hc
  have hu : u≠0 := fun hz => hc (by rw [hz];ring)
  have hv := right_ne_zero_of_mul hc
  have hw := inv_ne_zero hu
  apply Repeated.normalized (h.dil hw) (hg.dilate hw h.degree.le h.rows.degB) _
    (mul_ne_zero hv hw)
  have hm : ((X+C u)^2).natDegree≤2 := by rw [natDegree_pow,natDegree_X_add_C]
  rw [hd,dil_mul _ hm (natDegree_X_add_C v).le,dil_pow _ (natDegree_X_add_C u).le 2,
    (Balanced.dil_linear _ _).1,(Balanced.dil_linear _ _).1,mul_inv_cancel₀ hu]

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {A : (ResidueField V)[X]}

theorem Chart.line_only (h : Chart r A) (hc : A.coeff 0≠0) :
    line (A.coeff 2) (A.coeff 1) (A.coeff 0)=0 ∧
    disc (A.coeff 2) (A.coeff 1) (A.coeff 0)≠0 ∧ A.coeff 2≠0 := by
  obtain ⟨_,_,_,_,hg⟩ := h.first_layer hc
  have hd := h.face.disc_ne hg hc
  have hl := h.face.factors.resolve_right hd
  refine ⟨hl,hd,?_⟩
  intro he
  apply hc
  unfold line at hl
  rw [he] at hl
  linear_combination 2*hl-A.coeff 0*(zero13 (F:=ResidueField V))

end MF01.LastGate.CrossLift
