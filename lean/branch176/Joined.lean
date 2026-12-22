import Seven
import Denominators
import SliceRows
import SliceData

/-! A strict_probe corollary. The witness, valuation and all the old constraints
survive. Only the separated unequal-value case acquires the regularity test. -/
namespace MF01.Fibre
open Polynomial LastGate IsLocalRing
set_option maxHeartbeats 1800000
variable {F : Type*} [Field F] [CharP F 13]

theorem noTwo (b c d e g : F) {S U L E : F[X]} (hg : g≠0)
    (h : Six (unitOutput 2 b c d e g) S U L E) : False := by
  have he : Six (Slice.output (↑(0:ℕ)) ⟨b,c,d,e,g⟩) S U L E := by
    simpa [Slice.output,Slice.quintic,unitOutput,quintic] using h
  exact hg (Slice.checked.sound (Slice.equations (T:=0) he))

def OpenFilter (r : Core F 11 16) : Prop :=
  r.d=0 ∨ r.θ=0 ∨
  ∃ a b c d e : F, universal r.d r.θ r.D = unitOutput a b c d e (-r.θ) ∧
    a≠2 ∧ Away (((a-2)⁻¹)^2*(b-3)) ∧ Regular (((a-2)⁻¹)^2*(b-3))

theorem refineCore (r : Core F 11 16) : OpenFilter r := by
  by_cases h : r.θ=0
  · exact .inr (.inl h)
  rcases filter seven r with hd|ht|⟨a,b,c,d,e,he,ha⟩
  · exact .inl hd
  · exact .inr (.inl ht)
  have hn : a≠2 := by
    rintro rfl
    have hu := r.prog.toSix
    rw [he] at hu
    exact noTwo b c d e _ (neg_ne_zero.mpr h) hu
  have hx := ha.resolve_left hn
  have ht : Away (((a-2)⁻¹)^2*(b-3)) := by
    intro t hm
    simp [allowed] at hm
    simp only [Exceptional,not_or] at hx
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Nat.cast_zero,Nat.cast_ofNat] <;> tauto
  exact .inr (.inr ⟨a,b,c,d,e,he,hn,ht,denominators ht⟩)

def Refined176 : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 11 16) (r : Core (ResidueField V) 11 16),
      OpenFilter r ∧ shape 11 16 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 11 16, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V)))

theorem retain (h : LiftFiltered 11 16) : Refined176 := by
  obtain ⟨V,hV,c,r,hr⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  exact ⟨V,hV,c,r,refineCore r,hr⟩

theorem strict176 (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ Refined176 ∨ ProbeFiltered ∨ ContactBalanced := by
  rcases strict_probe p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl (retain h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
#print axioms noTwo
#print axioms refineCore
#print axioms retain
#print axioms strict176
#check strict176
end MF01.Fibre
