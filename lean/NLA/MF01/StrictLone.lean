import NLA.MF01.StrictJet
import NLA.MF01.TripleExclude

/-! The separated square branch has only the 16+16 endpoint. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def WithLone (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    c.reduce.S=(X^4*(X-1)^4)^2 ∧ c.reduce.P=X^16*(X-1)^16 ∧
    r.D=X^6*(X-1)^3 ∧ r.top.natDegree≤5 ∧ Ends.Earliest c 0 ∧
    ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*X^2) A u

theorem WithJet.withLone [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : WithJet r c) : WithLone r c := by
  intro hw
  obtain ⟨hθ,hp,t,ht,hs,hP,hD,hn,he,hr,ha⟩ := h hw
  rcases ht with ht|ht
  · subst t
    have hu := hn.resolve_right (fun h => h.1 rfl)
    rw [map_zero,add_zero] at hs hP hD ha
    refine ⟨hθ,hp,?_,?_,?_,hu.2,he,ha⟩
    · rw [hs];ring
    · rw [hP];ring
    rw [hD];ring
  exact False.elim (Ends.Triple.exclude (hr ht))

end ContactLift

def LoneTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.WithLone r u))

theorem JetTwelve.withLone (h : JetTwelve) : LoneTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.withLone⟩

end LastGate
open LastGate

theorem strict_lone (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ LoneTwelve ∨ ContactBalanced := by
  rcases strict_jet p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.withLone))
  · exact .inr (.inr (.inr h))

end MF01
