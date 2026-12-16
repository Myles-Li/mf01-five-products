import NLA.MF01.CollisionClass

open Polynomial IsLocalRing

namespace MF01.Hermite19

/-- This is still a necessary condition only. In particular a zero-residue
    endpoint parameter is not a zero endpoint parameter upstairs. -/
theorem classified_system (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
    ∃ (z a b : ResidueField V) (m : (ResidueField V)[X]),
      m.Monic ∧ m.natDegree = 4 ∧ (z = 0 ∨ a = 0) ∧
      (z = 0 → m = X^4 → a = 0 ∧ b ≠ 0) ∧
      (z = 0 → m.coeff 3 = 0 → a = 0 ∧ m.coeff 1 = 0 ∧ (b = 0 ∨ m = X^4) ∧
        Terms19.evenFactor (m.coeff 2) (m.coeff 0) = 0) ∧
      rootFree ((X+C z)^9*(X^19-C (z^19))*m +
        (C (b*9)*X^19 + C (a*12)*X^27)) := by
  obtain ⟨V,hp,z,a,b,m,hm,hd,ha,hn,h⟩ := root_free_system hc
  let _ : CharP (ResidueField V) 19 := hp
  refine ⟨V,hp,z,a,b,m,hm,hd,ha,hn,?_,h⟩
  intro hz hx
  subst z
  exact zero_cubic_collision hm hd hx a b h

end MF01.Hermite19
