import NLA.MF01.StrictRecovered
import NLA.MF01.TwinsPureEven

/-! Pass any refinement of the surviving separated square through the
full program reduction. Specialize it to the pure even alternative. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

abbrev TwinCondition := ∀ {V : ValuationSubring AlgClosureReal}, IntegralUnit V 12 14 → Prop

namespace ContactLift

def WithRefinement (T : TwinCondition) (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    c.reduce.S=(X^4*(X-1)^4)^2 ∧ c.reduce.P=X^16*(X-1)^16 ∧
    r.D=X^6*(X-1)^3 ∧ r.top.natDegree≤5 ∧ Ends.Earliest c 0 ∧ T c ∧
    ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*X^2) A u

end ContactLift

def RefinedTwelve (T : TwinCondition) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.WithRefinement T r u))

theorem refine_twelve {T : TwinCondition}
    (step : ∀ {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
      {c : IntegralUnit V 12 14}, ContactLift.Ends.Twins.RecoveredPairs c → T c)
    (h : RecoveredTwelve) : RefinedTwelve T := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  refine .inr ⟨hd,hz,he,u,ht,hp,?_⟩
  intro hw
  obtain ⟨hθ,hS,hs,hP,hD,hn,he',hx,ha⟩ := ho hw
  exact ⟨hθ,hS,hs,hP,hD,hn,he',step hx,ha⟩

abbrev PureEvenTwelve := RefinedTwelve (@ContactLift.Ends.Twins.PureEvenPairs)

end LastGate
open LastGate

theorem strict_pure_even (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ PureEvenTwelve ∨ ContactBalanced := by
  rcases strict_recovered p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (refine_twelve (T:=@ContactLift.Ends.Twins.PureEvenPairs)
      (fun h => ContactLift.Ends.Twins.pure_even_pairs h) h)))
  · exact .inr (.inr (.inr h))

end MF01
