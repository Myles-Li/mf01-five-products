import NLA.MF01.StrictContact
import NLA.MF01.ContactFamilies

/-! Four parametric shapes cover every square of the separated
(12,14) reduction. In true degree seven, two remain. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def Classified (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧ shapes c.reduce.P ∧
    (r.top.natDegree=7 →
      (∃ t, c.reduce.P=X^12*(X-1)^18*(X+C t)^2) ∨
      (∃ t, c.reduce.P=(X^3*(X-1)^4*(X+C t))^4)) ∧
    ∃ D, D.Monic ∧ D.natDegree=3 ∧ c.reduce.S=T (ResidueField V)*D ∧
      r.D=X^2*(X-1)*D^2 ∧ Families D ∧
      ((X∣D ∧ r.top.natDegree≤5) ∨
        (¬ X∣D ∧ X-1∣D ∧ r.top.natDegree=7 ∧ (X-1)^3∣r.D)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B D A u

theorem Obstruction.classified [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : Obstruction r c) : Classified r c := by
  intro hw
  obtain ⟨ht,hp,D,hm,h3,he,hD,hd,A,u,ha⟩ := h hw
  have hf := ha.families c.reduce.prog.toSix he hm h3
    (hd.imp And.left (fun hh => hh.2.1))
  refine ⟨ht,hp,hf.outputs he hp,?_,D,hm,h3,he,hD,hf,hd,A,u,ha⟩
  intro h7
  rcases hd with ⟨-,h5⟩|⟨hx,-⟩
  · omega
  exact hf.high he hp hx

end ContactLift

def FamilyTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.Classified r u))

theorem ContactTwelve.families (h : ContactTwelve) : FamilyTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.classified⟩

end LastGate
open LastGate

theorem strict_families (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ FamilyTwelve ∨ ContactBalanced := by
  rcases strict_contact p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.families))
  · exact .inr (.inr (.inr h))

end MF01
