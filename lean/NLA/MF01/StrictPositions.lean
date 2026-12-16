import NLA.MF01.StrictQuarter
import NLA.MF01.ContactQuarterRefine

/-! The residual fourth-power family now has at most seven
positions. Both endpoint positions are included. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def Quarter.List7 {F : Type*} [Field F] (t : F) : Prop :=
  t=0 ∨ t+1=0 ∨ t=1 ∨ t+8=0 ∨ t+9=0 ∨ t^2+10*t+1=0

theorem Quarter.seven [CharP (ResidueField V) 13]
    (c : IntegralUnit V 12 14) {t : ResidueField V}
    (hs : c.reduce.S=Quarter.oct t^2) (hp : c.reduce.S^2=c.reduce.P)
    (h : Quarter.List8 t) : Quarter.List7 t := by
  by_cases ht : t=0
  · exact .inl ht
  by_cases ht' : 1+t=0
  · exact .inr (.inl (by rw [add_comm];exact ht'))
  have hx := (Quarter.front c ht ht' hs hp).ne_three ht ht' hs
  unfold Quarter.List8 at h
  unfold Quarter.List7
  exact h.imp_right (fun hu => hu.imp_right (fun hv => hv.imp_right
    (fun hw => hw.resolve_left hx)))

def Positions (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ t : ResidueField V, Quarter.List7 t ∧
      c.reduce.S=(X^3*(X-1)^4*(X+C t))^2 ∧
      c.reduce.P=(X^3*(X-1)^4*(X+C t))^4 ∧
      r.D=X^2*(X-1)^3*(X+C t)^4 ∧
      ((t=0 ∧ r.top.natDegree≤5) ∨ (t≠0 ∧ r.top.natDegree=7)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*(X+C t)^2) A u

theorem FiniteFourth.positions [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : FiniteFourth r c) : Positions r c := by
  intro hw
  obtain ⟨hθ,hp,t,ht,hs,hP,hD,hn,ha⟩ := h hw
  exact ⟨hθ,hp,t,Quarter.seven c hs hp ht,hs,hP,hD,hn,ha⟩

end ContactLift

def PositionTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.Positions r u))

theorem QuarterTwelve.positions (h : QuarterTwelve) : PositionTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.positions⟩

end LastGate
open LastGate

theorem strict_positions (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ PositionTwelve ∨ ContactBalanced := by
  rcases strict_quarter p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.positions))
  · exact .inr (.inr (.inr h))

end MF01
