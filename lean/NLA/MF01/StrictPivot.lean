import NLA.MF01.StrictFirst
import NLA.MF01.SevenSolve

/-! Degree-seven filter for the four surviving pairs. The balanced pair
uses no extra contact at the separated endpoint. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal} {a b : ℕ}
local notation "π" => residue V

def pivotBalancedCases (c : LocalData V 13 13) : Prop :=
  (Balanced.Regular c ∧ Balanced.γ c=0 ∧ LiftShapes.Families (c.Q.map π)) ∨
  (Balanced.Exceptional c ∧ (c.Q.map π).coeff 5≠0 ∧
    ∃ r : Core (ResidueField V) 13 13,
      LiftShapes.Collision r (Balanced.v c) (Balanced.γ c) (c.Q.map π) ∧ Seven.Reduced r)

def pivotBalancedFiltered : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ c : LocalData V 13 13, pivotBalancedCases c

theorem Filtered.pivot_balanced (h : Filtered 13 13) : pivotBalancedFiltered := by
  obtain ⟨V,hV,c,hc⟩ := h.first_balanced
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,?_⟩
  rcases hc with hr|⟨he,hn,r,hr⟩
  · exact .inl hr
  exact .inr ⟨he,hn,r,hr,Seven.reduced r hr.zero hr.degree⟩

def PivotFiltered (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      shape a b r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        (r.top.natDegree=7 → Seven.Solvable r.top ∨ Seven.SpecialSquare r)))

theorem Filtered.pivot (h : Filtered a b) (hp : Covered a b) (hb : 14≤b) :
    PivotFiltered a b := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,?_⟩
  rcases h5 with ⟨hd,hz,he⟩|⟨hd,hz,he⟩
  · obtain ⟨-,-,-,ht,-⟩ := r.cases.resolve_left
      (fun hu => zero_ne_one (hd.symm.trans hu.1))
    have ha : a≠13 := by unfold Covered Pair26 at hp;omega
    refine .inl ⟨hd,hz,he,ht ha,?_⟩
    rcases le_or_gt r.top.natDegree 6 with h|h
    · exact .inl h
    have hg := (h4.2.2 hd h).1
    exact .inr ⟨hg,Seven.reduced r hd hg⟩
  exact .inr ⟨hd,hz,he,fun hu => Seven.separated_or_solve r hu hp hb⟩

end LastGate
open LastGate

theorem strict_pivot (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    PivotFiltered 10 17 ∨ PivotFiltered 11 16 ∨ PivotFiltered 12 14 ∨
      pivotBalancedFiltered := by
  rcases strict_sextic p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl (h.pivot (.inl ⟨rfl,rfl⟩) (by decide))
  · exact .inr (.inl (h.pivot (.inr (.inl ⟨rfl,rfl⟩)) (by decide)))
  · exact .inr (.inr (.inl (h.pivot (.inr (.inr (.inl ⟨rfl,rfl⟩))) (by decide))))
  · exact .inr (.inr (.inr h.pivot_balanced))

end MF01
