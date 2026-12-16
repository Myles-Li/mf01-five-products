import NLA.MF01.StrictSextic
import NLA.MF01.CollisionFirst13
import NLA.MF01.LiftShapesComplete

/-! When the endpoints coincide after reduction, a genuine seventh coefficient
forces the linear coefficient to be nonzero. Includes arbitrary θ. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

def firstBalancedCases (c : LocalData V 13 13) : Prop :=
  (Balanced.Regular c ∧ Balanced.γ c=0 ∧ LiftShapes.Families (c.Q.map π)) ∨
  (Balanced.Exceptional c ∧ (c.Q.map π).coeff 5≠0 ∧
    ∃ r : Core (ResidueField V) 13 13,
      LiftShapes.Collision r (Balanced.v c) (Balanced.γ c) (c.Q.map π))

theorem first_balanced_cases [CharP (ResidueField V) 13] (c : LocalData V 13 13) :
    firstBalancedCases c := by
  rcases LiftShapes.alternatives c with h|⟨he,r,hr⟩
  · exact .inl h
  refine .inr ⟨he,?_,r,hr⟩
  have hh := r.collision_first hr.zero hr.degree
  rw [hr.first] at hh
  exact hh

def firstBalancedFiltered : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ c : LocalData V 13 13, firstBalancedCases c

theorem Filtered.first_balanced (h : Filtered 13 13) : firstBalancedFiltered := by
  obtain ⟨V,hV,c,-⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  exact ⟨V,hV,c,first_balanced_cases c⟩

def firstTwelveFiltered : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧
          r.top.coeff 1≠0))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32))

theorem Filtered.first_twelve (h : Filtered 12 14) : firstTwelveFiltered := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,?_⟩
  rcases h5 with ⟨hd,hz,he⟩|h
  · obtain ⟨-,-,-,ht,-⟩ := r.cases.resolve_left
      (fun hu => zero_ne_one (hd.symm.trans hu.1))
    refine .inl ⟨hd,hz,he,ht (by decide),?_⟩
    rcases le_or_gt r.top.natDegree 6 with h|h
    · exact .inl h
    have hg := (h4.2.2 hd h).1
    exact .inr ⟨hg,r.collision_first hd hg⟩
  exact .inr h

end LastGate
open LastGate

theorem strict_first (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Filtered 10 17 ∨ Filtered 11 16 ∨ firstTwelveFiltered ∨ firstBalancedFiltered := by
  rcases strict_sextic p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.first_twelve))
  · exact .inr (.inr (.inr h.first_balanced))

end MF01
