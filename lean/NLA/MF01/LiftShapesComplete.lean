import NLA.MF01.LiftShapesExceptional
import NLA.MF01.Exclude22

/-! Use the verified normalized elimination to discharge the temporary
    centered hypothesis. The exceptional chart retains its degree seven. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {z γ : F} {M : F[X]}

theorem LiftShapes.no_scaled : LiftShapes.NoScaled F :=
  fun _ _ _ _ _ h => Chart22.exclude h

theorem Balanced.FrobRows.gamma_zero (h : Balanced.FrobRows z γ M) : γ=0 :=
  LiftShapes.gamma_zero (LiftShapes.noTheta LiftShapes.no_scaled) h

theorem Balanced.FrobRows.classify (h : Balanced.FrobRows z γ M)
    (hpow : ∀ x : F, ∃ y : F, y^13=x) : γ=0 ∧ LiftShapes.Families M :=
  LiftShapes.classify (LiftShapes.noTheta LiftShapes.no_scaled) hpow h

theorem Balanced.FrobRows.closed [IsAlgClosed F] (h : Balanced.FrobRows z γ M) :
    γ=0 ∧ LiftShapes.Families M :=
  LiftShapes.over_closed LiftShapes.no_scaled h

theorem LiftShapes.full_rows [IsAlgClosed F] {S B L E : F[X]}
    (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows ((X^26-C (z^26))*M+C γ*X^13) S B L E) :
    γ=0 ∧ LiftShapes.Families M :=
  (show Balanced.FrobRows z γ M from ⟨hm,hd,_,_,_,_,r⟩).closed

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem Balanced.FrobRows.residue {z g : ResidueField V} {Q : (ResidueField V)[X]}
    (h : Balanced.FrobRows z g Q) : g=0 ∧ LiftShapes.Families Q :=
  LiftShapes.over_residue LiftShapes.no_scaled h

theorem Balanced.Regular.classify {c : LocalData V 13 13} (h : Balanced.Regular c) :
    Balanced.γ c=0 ∧ LiftShapes.Families (c.Q.map π) :=
  LiftShapes.regular LiftShapes.no_scaled h

namespace LiftShapes

theorem alternatives (c : LocalData V 13 13) :
    (Balanced.Regular c ∧ Balanced.γ c=0 ∧ Families (c.Q.map π)) ∨
    (Balanced.Exceptional c ∧ ∃ r : Core (ResidueField V) 13 13,
      Collision r (Balanced.v c) (Balanced.γ c) (c.Q.map π)) := by
  rcases Balanced.alternatives c with hr|he
  · exact .inl ⟨hr,hr.classify⟩
  exact .inr ⟨he,he.2.2.2.2.to_core⟩

theorem after_seven
    (h7 : ∀ r : Core (ResidueField V) 13 13, r.d=0 → r.top.natDegree=7 → False)
    (c : LocalData V 13 13) :
    Balanced.Regular c ∧ Balanced.v c=0 ∧ Balanced.γ c=0 ∧
    π (Balanced.A c)=0 ∧ π (Balanced.B c)=0 ∧ π c.t=0 ∧
    (π c.z≠0 ∨ c.Q.map π≠X^6) ∧ Balanced.FrobRows (π c.z) 0 (c.Q.map π) ∧
    Families (c.Q.map π) := by
  apply after_tests no_scaled _ c
  intro v g Q he
  obtain ⟨r,hr⟩ := he.to_core
  exact h7 r hr.zero hr.degree

end LiftShapes
end MF01.LastGate
