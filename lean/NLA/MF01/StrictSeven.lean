import NLA.MF01.StrictPivot
import NLA.MF01.SevenNoLift

/-! In the degree-seven cases, including the separated charts with
right contact at least 14, the ninth row always solves for one coefficient.
Keep the integral data of the normalized output in each separated chart. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal} {a b : ℕ}
local notation "π" => residue V

def LiftFiltered (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      shape a b r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V a b, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V)))

theorem solve_unit [CharP (ResidueField V) 13] (r : Core (ResidueField V) a b)
    (u : IntegralUnit V a b) (he : universal r.d r.θ r.D=u.P.map π)
    (hp : Covered a b) (hb : 14≤b) (hu : r.top.natDegree=7) :
    Seven.Solvable r.top := by
  rcases Seven.separated_or_solve r hu hp hb with h|⟨hb',-,-,w,hw,-,hs⟩
  · exact h
  have ha : a=12 := by unfold Covered Pair26 at hp;omega
  subst a b
  rw [he] at hs
  exact (Seven.no_lift u hw hs).elim

theorem PivotFiltered.lift (h : PivotFiltered a b) (hp : Covered a b) (hb : 14≤b) :
    LiftFiltered a b := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  rcases h5 with h|⟨-,hz,-⟩
  · exact ⟨V,hV,c,r,h1,h2,h3,h4,Seven.collision_solve r h.1,.inl h⟩
  obtain ⟨u,ht⟩ := c.integralUnit hz
  obtain ⟨n,hn,hP⟩ := u.reduce.to_nine (by unfold Covered Pair26 at hp;omega)
    (by unfold Covered Pair26 at hp;omega) (by omega) (by unfold Covered Pair26 at hp;omega)
  have he : universal n.core.d n.core.θ n.core.D=u.P.map (residue V) := by
    change universal 1 n.θ n.D=_
    rw [universal,map_one]
    exact hP
  exact ⟨V,hV,c,n.core,⟨n.core.top_const,.inl ⟨rfl,n.core.separate_shape hp rfl⟩⟩,
    n.core.all_tests,split_all n.core,restrictions n.core hp (classify_sextic n.core),
    solve_unit n.core u he hp hb,.inr ⟨rfl,hz,hn.trans ht,u,hn,he⟩⟩

end LastGate
open LastGate

theorem strict_seven (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ LiftFiltered 12 14 ∨
      pivotBalancedFiltered := by
  rcases strict_pivot p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl (h.lift (.inl ⟨rfl,rfl⟩) (by decide))
  · exact .inr (.inl (h.lift (.inr (.inl ⟨rfl,rfl⟩)) (by decide)))
  · exact .inr (.inr (.inl (h.lift (.inr (.inr (.inl ⟨rfl,rfl⟩))) (by decide))))
  · exact .inr (.inr (.inr h))

end MF01
