import NLA.MF01.StrictTangent
import NLA.MF01.TwinsRamified

/-! Determination of the two local scales for the remaining late quartic. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def WithRamified (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    c.reduce.S=(X^4*(X-1)^4)^2 ∧ c.reduce.P=X^16*(X-1)^16 ∧
    r.D=X^6*(X-1)^3 ∧ r.top.natDegree≤5 ∧ Ends.Earliest c 0 ∧ Ends.Twins.RamifiedPairs c ∧
    ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*X^2) A u

theorem WithTangent.withRamified [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : WithTangent r c) : WithRamified r c := by
  intro hw
  obtain ⟨hθ,hp,hs,hP,hD,hn,he,hx,ha⟩ := h hw
  exact ⟨hθ,hp,hs,hP,hD,hn,he,Ends.Twins.ramified_pairs hx,ha⟩

end ContactLift

def RamifiedTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.WithRamified r u))

theorem TangentTwelve.withRamified (h : TangentTwelve) : RamifiedTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.withRamified⟩

end LastGate
open LastGate

theorem strict_ramified (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ RamifiedTwelve ∨ ContactBalanced := by
  rcases strict_tangent p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.withRamified))
  · exact .inr (.inr (.inr h))

end MF01
