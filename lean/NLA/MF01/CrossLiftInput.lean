import NLA.MF01.LiftShapesComplete

/-! Unit endpoints in the characteristic-zero valuation model.
    Keep the independent Hermite parameter; no fourteenth contact is used. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

structure Chart (r : LocalData V 13 13) (D : (ResidueField V)[X]) : Prop where
  regular : Balanced.Regular r
  unit : π r.z≠0
  monic : D.Monic
  degree : D.natDegree=3
  square : r.Q.map π=D^2

variable {r : LocalData V 13 13} {D : (ResidueField V)[X]}

theorem split (hr : Balanced.Regular r) (hz : π r.z≠0) :
    (∃ D, Chart r D) ∨ LiftShapes.Quadratic (r.Q.map π) ∨ LiftShapes.Even (r.Q.map π) := by
  rcases hr.classify.2 with ⟨D,hm,hd,hs⟩|h
  · exact .inl ⟨D,hr,hz,hm,hd,hs⟩
  exact .inr h

namespace Chart
variable (h : Chart r D)
include h

lemma integral_parameter : ∃ k : V, k≠0 ∧ π k=0 ∧ Balanced.g r=V.subtype k ∧
    r.P=(X^2-C (r.z^2))^13*r.Q+C k*Balanced.H r.z := by
  have hg : Balanced.g r∈V := by
    by_contra hu
    exact h.unit (Balanced.nonintegral r hu)
  let k : V := ⟨Balanced.g r,hg⟩
  have hk : Balanced.g r*(V.subtype 1)^7=V.subtype k := by
    rw [map_one,one_pow,mul_one];rfl
  have ht := (Balanced.integral_case r hk).2.2.2.2.1
  rw [h.regular.classify.1,eq_comm] at ht
  have hh := (mul_eq_zero.mp ht).resolve_right (pow_ne_zero 12 h.unit)
  have hn : k≠0 := by
    intro he
    apply Balanced.nzg r
    change V.subtype k=0
    rw [he,map_zero]
  refine ⟨k,hn,hh,rfl,?_⟩
  simpa only [scaleRoots_one,mul_one,Balanced.block_eq] using Balanced.integral_output r hk

lemma residual : r.P.map π=(X^26-C ((π r.z)^26))*D^2 := by
  rw [h.regular.2.2.1,Balanced.frob,h.regular.classify.1,h.square,map_zero,zero_mul,add_zero]

lemma rows : FullRows ((X^26-C ((π r.z)^26))*D^2)
    (r.S.map π) (r.B.map π) (r.L.map π) (r.E.map π) := by
  rw [← h.residual]
  exact (r.prog.map π).full

end Chart
end MF01.LastGate.CrossLift
