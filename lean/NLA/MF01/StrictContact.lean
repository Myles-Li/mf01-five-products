import NLA.MF01.StrictSeven
import NLA.MF01.ContactObstruction
import NLA.MF01.ContactThree
import NLA.MF01.CrossLiftComplete

/-! Two simultaneous refinements for sum 26. In the balanced case
the additional classification is used only at distinct endpoints. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

def ContactTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.Obstruction r u))

theorem LiftFiltered.contact (h : LiftFiltered 12 14) : ContactTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ContactLift.obstruction r u hd ht hp⟩

def contactCases (c : LocalData V 13 13) : Prop :=
  pivotBalancedCases c ∧
  (Balanced.Regular c → π c.z≠0 →
    (∃ a, c.Q.map π=X^4*(X+C a)^2) ∨
    (∃ b, c.Q.map π=X^2*(X^2+C b)^2) ∨
    LiftShapes.Quadratic (c.Q.map π) ∨ LiftShapes.Even (c.Q.map π))

def ContactBalanced : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ c : LocalData V 13 13, contactCases c

theorem contact_balanced (h : pivotBalancedFiltered) : ContactBalanced := by
  obtain ⟨V,hV,c,hc⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  exact ⟨V,hV,c,hc,fun hr hz => CrossLift.regular_cases hr hz⟩

end LastGate
open LastGate

theorem strict_contact (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ ContactTwelve ∨ ContactBalanced := by
  rcases strict_seven p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.contact))
  · exact .inr (.inr (.inr (contact_balanced h)))

end MF01
