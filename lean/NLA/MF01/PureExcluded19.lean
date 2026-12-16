import NLA.MF01.PureFinish19
import NLA.MF01.ColClass19

/-! The pure quartic cannot lift to a characteristic-zero collision. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19
open Terms19.ColPack.AtZero

namespace CollisionInput

variable {V : ValuationSubring K} [CharP (ResidueField V) 19] (c : CollisionInput V)
local notation "π" => residue V

theorem not_pure : c.m.map π ≠ X^4 := by
  intro h
  exact (Pure.alternatives c h).elim Pure.Series.no_outer Pure.Series.no_inner

theorem second_vanishes : π c.b=0 :=
  not_ne_iff.mp fun h => c.not_pure (c.pure_iff.mpr h)

theorem two_cases :
    π c.a=0 ∧ π c.b=0 ∧ c.m.map π ≠ X^4 ∧
      (((c.m.map π).coeff 3=0 ∧ (c.m.map π).coeff 1=0 ∧
        Terms19.evenFactor ((c.m.map π).coeff 2) ((c.m.map π).coeff 0)=0) ∨
       ((c.m.map π).coeff 3≠0 ∧ ∃ k, shapes ((c.m.map π).coeff 3) k=0 ∧
          c.m.map π=(X^2+C (10*(c.m.map π).coeff 3)*X+C k)^2)) := by
  refine ⟨c.first_vanishes,c.second_vanishes,c.not_pure,?_⟩
  rcases c.classified.2 with he|he|he
  · exact (c.not_pure he.2).elim
  · exact .inl he.2
  exact .inr he.2

end CollisionInput

theorem nonpure_collision (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      ∃ c : CollisionInput V, residue V c.a=0 ∧ residue V c.b=0 ∧
        c.m.map (residue V) ≠ X^4 := by
  obtain ⟨V,hp,⟨c⟩⟩ := surviving_collision hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,c,c.first_vanishes,c.second_vanishes,c.not_pure⟩

end MF01.Hermite19
