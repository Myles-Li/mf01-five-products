import NLA.MF01.StrictFourth
import NLA.MF01.ContactQuarterRead

/-! The fourth power is confined to six rational positions and
the roots of one quadratic, without restricting the residue field. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

theorem Quarter.limit [CharP (ResidueField V) 13]
    (c : IntegralUnit V 12 14) {t : ResidueField V}
    (hs : c.reduce.S=Quarter.oct t^2) (hp : c.reduce.S^2=c.reduce.P) :
    Quarter.List8 t := by
  by_cases ht : t=0
  · exact .inl ht
  by_cases ht' : 1+t=0
  · exact .inr (.inl (by rw [add_comm];exact ht'))
  let D := (X-1)*(X+C t)^2
  have hD : c.reduce.S=T (ResidueField V)*D := by
    rw [hs,Quarter.oct,T]
    unfold D
    ring
  have hv := Quarter.front c ht ht' hs hp
  obtain ⟨A,u,L,E,ha,hT,hr⟩ := hv.direction hD (dvd_mul_right _ _)
  have h8 := natDegree_eq_of_le_of_coeff_ne_zero c.reduce.prog.degB
    (c.reduce.prog.topB.trans_ne one_ne_zero)
  exact Quarter.Test.restrict ht ht' hD rfl hv.octic h8 ha hT hr

def FiniteFourth (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ t : ResidueField V, Quarter.List8 t ∧
      c.reduce.S=(X^3*(X-1)^4*(X+C t))^2 ∧
      c.reduce.P=(X^3*(X-1)^4*(X+C t))^4 ∧
      r.D=X^2*(X-1)^3*(X+C t)^4 ∧
      ((t=0 ∧ r.top.natDegree≤5) ∨ (t≠0 ∧ r.top.natDegree=7)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*(X+C t)^2) A u

theorem FourthOnly.finite [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : FourthOnly r c) : FiniteFourth r c := by
  intro hw
  obtain ⟨hθ,hp,t,hs,hP,hD,hn,ha⟩ := h hw
  exact ⟨hθ,hp,t,Quarter.limit c hs hp,hs,hP,hD,hn,ha⟩

end ContactLift

def QuarterTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.FiniteFourth r u))

theorem FourthTwelve.quarter (h : FourthTwelve) : QuarterTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.finite⟩

end LastGate
open LastGate

theorem strict_quarter (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ QuarterTwelve ∨ ContactBalanced := by
  rcases strict_fourth p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.quarter))
  · exact .inr (.inr (.inr h))

end MF01
