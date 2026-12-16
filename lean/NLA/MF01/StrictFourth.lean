import NLA.MF01.ContactPairEnd

/-! The separated square case of (12,14) leaves only a single
fourth-power family, including the two endpoint parameters. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def FourthOnly (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ t : ResidueField V,
      c.reduce.S=(X^3*(X-1)^4*(X+C t))^2 ∧
      c.reduce.P=(X^3*(X-1)^4*(X+C t))^4 ∧
      r.D=X^2*(X-1)^3*(X+C t)^4 ∧
      ((t=0 ∧ r.top.natDegree≤5) ∨ (t≠0 ∧ r.top.natDegree=7)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B ((X-1)*(X+C t)^2) A u

theorem Focus.fourth_only [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : Focus r c) : FourthOnly r c := by
  intro hw
  obtain ⟨hθ,hp,-,-,D,-,-,he,hD,hf,hd,ha⟩ := h hw
  rcases hf with ⟨t,ht,h1,h2⟩|⟨t,h1⟩
  · exact (Pair.exclude c he hp h1 ht h2).elim
  subst D
  refine ⟨hθ,hp,t,?_,?_,?_,?_,ha⟩
  · rw [he,T];ring
  · rw [← hp,he,T];ring
  · rw [hD];ring
  have ht : X∣((X-1)*(X+C t)^2) ↔ t=0 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp
  rcases hd with ⟨hx,h5⟩|⟨hx,-,h7,-⟩
  · exact .inl ⟨ht.mp hx,h5⟩
  exact .inr ⟨mt ht.mpr hx,h7⟩

end ContactLift

def FourthTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.FourthOnly r u))

theorem LevelTwelve.fourth_only (h : LevelTwelve) : FourthTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.fourth_only⟩

end LastGate
open LastGate

theorem strict_fourth (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ FourthTwelve ∨ ContactBalanced := by
  rcases strict_levels p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.fourth_only))
  · exact .inr (.inr (.inr h))

end MF01
