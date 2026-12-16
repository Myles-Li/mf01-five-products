import NLA.MF01.StrictPositions
import NLA.MF01.ContactQuarterLayer

/-! Every external parameter has two co-leading local terms.
The same conditions hold at the position of rank loss. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def WithDepth (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ t : ResidueField V, Quarter.List7 t ∧
      c.reduce.S=(X^3*(X-1)^4*(X+C t))^2 ∧
      c.reduce.P=(X^3*(X-1)^4*(X+C t))^4 ∧
      r.D=X^2*(X-1)^3*(X+C t)^4 ∧
      ((t=0 ∧ r.top.natDegree≤5) ∨ (t≠0 ∧ r.top.natDegree=7)) ∧
      (t≠0 → 1+t≠0 → ∃ a w r u A N, Quarter.Layer c a w r u A N) ∧
      ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*(X+C t)^2) A u

theorem Positions.depth [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : Positions r c) : WithDepth r c := by
  intro hw
  obtain ⟨hθ,hp,t,ht,hs,hP,hD,hn,ha⟩ := h hw
  refine ⟨hθ,hp,t,ht,hs,hP,hD,hn,?_,ha⟩
  intro h0 h1
  exact (Quarter.front c h0 h1 hs hp).layer h0 h1 hs

end ContactLift

def DepthTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.WithDepth r u))

theorem PositionTwelve.depth (h : PositionTwelve) : DepthTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.depth⟩

end LastGate
open LastGate

theorem strict_depth (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ DepthTwelve ∨ ContactBalanced := by
  rcases strict_positions p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.depth))
  · exact .inr (.inr (.inr h))

end MF01
