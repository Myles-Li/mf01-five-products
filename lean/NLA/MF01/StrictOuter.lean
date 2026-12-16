import NLA.MF01.StrictDepth
import NLA.MF01.OuterExclude

/-! A square at separated endpoints for (12,14) can have no
further root outside the two endpoints. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def AtEnds (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ t : ResidueField V, (t=0 ∨ 1+t=0) ∧
      c.reduce.S=(X^3*(X-1)^4*(X+C t))^2 ∧
      c.reduce.P=(X^3*(X-1)^4*(X+C t))^4 ∧
      r.D=X^2*(X-1)^3*(X+C t)^4 ∧
      ((t=0 ∧ r.top.natDegree≤5) ∨ (t≠0 ∧ r.top.natDegree=7)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*(X+C t)^2) A u

theorem WithDepth.ends [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : WithDepth r c) : AtEnds r c := by
  intro hw
  obtain ⟨hθ,hp,t,ht,hs,hP,hD,hn,hl,ha⟩ := h hw
  refine ⟨hθ,hp,t,?_,hs,hP,hD,hn,ha⟩
  by_cases h0 : t=0
  · exact .inl h0
  by_cases h1 : 1+t=0
  · exact .inr h1
  obtain ⟨a,w,d,u,A,N,hL⟩ := hl h0 h1
  have hq : Outer.locusValue t=0 := by
    rcases ht with ht|ht|ht|ht|ht|ht
    · exact (h0 ht).elim
    · exact (h1 ((add_comm _ _).trans ht)).elim
    · rw [Outer.locusValue,ht,sub_self,zero_mul,zero_mul,zero_mul]
    · rw [Outer.locusValue,ht,mul_zero,zero_mul,zero_mul]
    · rw [Outer.locusValue,ht,mul_zero,zero_mul]
    rw [Outer.locusValue,ht,mul_zero]
  exact (Outer.exclude hL h0 h1 hq hs).elim

end ContactLift

def EndsTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.AtEnds r u))

theorem DepthTwelve.ends (h : DepthTwelve) : EndsTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.ends⟩

end LastGate
open LastGate

theorem strict_outer (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ EndsTwelve ∨ ContactBalanced := by
  rcases strict_depth p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.ends))
  · exact .inr (.inr (.inr h))

end MF01
