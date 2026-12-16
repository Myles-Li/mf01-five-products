import NLA.MF01.StrictNarrow
import NLA.MF01.ContactDouble

/-! No separated square with a double extra root at zero and
no extra root at one. The fourth-power parameters are unrestricted. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
variable {V : ValuationSubring AlgClosureReal}

namespace ContactLift

def PairOrFourth {F : Type*} [Field F] (D : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧ D=X*(X-1)*(X-C (t+1))) ∨
  (∃ t, D=(X-1)*(X+C t)^2)

def OutputPair {F : Type*} [Field F] (P : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧ P=X^14*(X-1)^16*(X-C (t+1))^2) ∨
  (∃ t, P=(X^3*(X-1)^4*(X+C t))^4)

lemma Narrow.refine_pair {F : Type*} [Field F] [CharP F 13]
    {D S B A P L E : F[X]} {u : F} (hn : Narrow D) (ha : Active S B D A u)
    (hp : Six P S B L E) (he : S=T F*D) (hs : S^2=P) :
    PairOrFourth D ∧ OutputPair P := by
  rcases hn with ⟨t,ht,hd|hd⟩|⟨t,hd⟩
  · exact (Double.exclude ha hp he hd ht).elim
  · exact ⟨.inl ⟨t,ht,hd⟩,.inl ⟨t,ht,by rw [← hs,he,T,hd];ring⟩⟩
  exact ⟨.inr ⟨t,hd⟩,.inr ⟨t,fourth he hs hd⟩⟩

def Remaining (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧ OutputPair c.reduce.P ∧
    (r.top.natDegree=7 →
      (∃ t, c.reduce.P=(X^3*(X-1)^4*(X+C t))^4)) ∧
    ∃ D, D.Monic ∧ D.natDegree=3 ∧ c.reduce.S=T (ResidueField V)*D ∧
      r.D=X^2*(X-1)*D^2 ∧ PairOrFourth D ∧
      ((X∣D ∧ r.top.natDegree≤5) ∨
        (¬ X∣D ∧ X-1∣D ∧ r.top.natDegree=7 ∧ (X-1)^3∣r.D)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B D A u

theorem Survives.remaining [CharP (ResidueField V) 13]
    {r : Core (ResidueField V) 12 14} {c : IntegralUnit V 12 14}
    (h : Survives r c) : Remaining r c := by
  intro hw
  obtain ⟨ht,hp,-,h7,D,hm,h3,he,hD,hf,hd,A,u,ha⟩ := h hw
  obtain ⟨hn,ho⟩ := hf.refine_pair ha c.reduce.prog.toSix he hp
  exact ⟨ht,hp,ho,h7,D,hm,h3,he,hD,hn,hd,A,u,ha⟩

end ContactLift

def DoubleTwelve : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 12 14) (r : Core (ResidueField V) 12 14),
      shape 12 14 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 12 14, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V) ∧ ContactLift.Remaining r u))

theorem NarrowTwelve.double (h : NarrowTwelve) : DoubleTwelve := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5,h6⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,h1,h2,h3,h4,h5,?_⟩
  rcases h6 with hl|⟨hd,hz,he,u,ht,hp,ho⟩
  · exact .inl hl
  exact .inr ⟨hd,hz,he,u,ht,hp,ho.remaining⟩

end LastGate
open LastGate

theorem strict_double (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ DoubleTwelve ∨ ContactBalanced := by
  rcases strict_narrow p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.double))
  · exact .inr (.inr (.inr h))

end MF01
