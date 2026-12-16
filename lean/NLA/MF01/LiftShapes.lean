import NLA.MF01.LiftShapesEven

/-! Apply the centered elimination to the genuine Frobenius rows.
    The exceptional residue test remains a separate explicit premise. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] [CharP F 13]
  {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem over_closed [IsAlgClosed F] (hn : NoScaled F) {z γ : F} {M : F[X]}
    (r : Balanced.FrobRows z γ M) : γ=0 ∧ Families M :=
  classify (noTheta hn) (fun x => IsAlgClosed.exists_pow_nat_eq x (by decide)) r

theorem over_residue (hn : NoScaled (ResidueField V))
    {z γ : ResidueField V} {M : (ResidueField V)[X]}
    (r : Balanced.FrobRows z γ M) : γ=0 ∧ Families M :=
  classify (noTheta hn) (fun x => Hermite19.Pure.residue_power x (by decide)) r

theorem regular (hn : NoScaled (ResidueField V)) {c : LocalData V 13 13}
    (hr : Balanced.Regular c) : Balanced.γ c=0 ∧ Families (c.Q.map π) :=
  over_residue hn hr.2.2.2

theorem after_tests (hn : NoScaled (ResidueField V))
    (v169 : ∀ (w g : ResidueField V) M, Balanced.ExceptionalRows w g M → False)
    (c : LocalData V 13 13) :
    Balanced.Regular c ∧ Balanced.v c=0 ∧ Balanced.γ c=0 ∧
    π (Balanced.A c)=0 ∧ π (Balanced.B c)=0 ∧ π c.t=0 ∧
    (π c.z≠0 ∨ c.Q.map π≠X^6) ∧ Balanced.FrobRows (π c.z) 0 (c.Q.map π) ∧
    Families (c.Q.map π) := by
  obtain ⟨hr,hv,hg,ha,hb,ht,hm,hf⟩ := Balanced.after_tests c
    (RingHom.id (ResidueField V)) v169 (fun _ _ _ h => gamma_zero (noTheta hn) h)
  exact ⟨hr,hv,hg,ha,hb,ht,hm,hf,(regular hn hr).2⟩

end MF01.LastGate.LiftShapes
