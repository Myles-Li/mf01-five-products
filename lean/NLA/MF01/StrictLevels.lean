import NLA.MF01.StrictDouble
import NLA.MF01.ContactPair

/-! For the two simple roots, retain the integral normalization
and identify the unique direction, including the value difference. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift
local notation "π" => residue V

def Pure (c : IntegralUnit V 12 14) (t : ResidueField V) : Prop :=
  ∃ (d u : V) (A : V[X]) (z : ResidueField V), d≠0 ∧ π d=0 ∧ c.θ=d*u ∧
    c.S^2-c.P=C d*A ∧ π u=0 ∧ z≠0 ∧ A.map π=C z*Pair.base t

theorem pure_pair [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {t : ResidueField V} {D : (ResidueField V)[X]}
    (he : c.reduce.S=T (ResidueField V)*D) (hs : c.reduce.S^2=c.reduce.P)
    (hd : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0) : Pure c t := by
  obtain ⟨d,u,A,hn,hz,hθ,hg,ha,hc⟩ := Pair.levels c he hs hd ht
  obtain ⟨z,hz',hA⟩ := Pair.force_base ha hc c.reduce.prog.toSix he hd ht
  exact ⟨d,u,A,z,hn,hz,hθ,hg,Pair.value_zero hc hA,hz',hA⟩

def Focus (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧ OutputPair c.reduce.P ∧
    (r.top.natDegree=7 →
      (∃ t, c.reduce.P=(X^3*(X-1)^4*(X+C t))^4)) ∧
    ∃ D, D.Monic ∧ D.natDegree=3 ∧ c.reduce.S=T (ResidueField V)*D ∧
      r.D=X^2*(X-1)*D^2 ∧ ((∃ t, t^2-2*t+7=0 ∧ D=X*(X-1)*(X-C (t+1)) ∧ Pure c t) ∨
        (∃ t, D=(X-1)*(X+C t)^2)) ∧
      ((X∣D ∧ r.top.natDegree≤5) ∨
        (¬ X∣D ∧ X-1∣D ∧ r.top.natDegree=7 ∧ (X-1)^3∣r.D)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B D A u

theorem Remaining.focus [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : Remaining r c) : Focus r c := by
  intro hw
  obtain ⟨ht,hp,ho,h7,D,hm,h3,he,hD,hf,hd,ha⟩ := h hw
  refine ⟨ht,hp,ho,h7,D,hm,h3,he,hD,?_,hd,ha⟩
  rcases hf with ⟨t,h1,h2⟩|h4
  · exact .inl ⟨t,h1,h2,pure_pair c he hp h2 h1⟩
  exact .inr h4

end ContactLift

def LevelTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.Focus r u))

theorem DoubleTwelve.levels (h : DoubleTwelve) : LevelTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.focus⟩

end LastGate
open LastGate

theorem strict_levels (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ LevelTwelve ∨ ContactBalanced := by
  rcases strict_double p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.levels))
  · exact .inr (.inr (.inr h))

end MF01
