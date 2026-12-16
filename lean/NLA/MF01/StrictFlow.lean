import NLA.MF01.StrictFour
import NLA.MF01.LastZero

/-! Differential conditions on all four residue systems, reached
directly from a real five-product program. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate

def split13 {F : Type*} [Field F] {a b : ℕ} (r : Core F a b) : Prop :=
  (r.θ=0 ∧ r.gap.coeff 0=0 ∧
   ((∃ N, r.top=N^2) ∨ ∃ t N, r.d^2≠4*t ∧ r.top=short r.d t*N^2) ∧
   (6<r.top.natDegree → r.d=1 ∧ r.S^2=universal r.d r.θ r.D ∧
      ∃ N, r.top=(1-X)*N^2)) ∨
  (∃ Q : F[X], Q≠0 ∧ relative r.top (reflect 16 r.S)=X^18*Q ∧
    reflect 16 r.S*Q=driving r.top r.prefixZ ∧ driverTests r.top Q r.θ (r.gap.coeff 0))

theorem split_all {V : ValuationSubring AlgClosureReal}
    [CharP (ResidueField V) 13] {a b : ℕ} (r : Core (ResidueField V) a b) :
    split13 r := by
  by_cases h : relative r.top (reflect 16 r.S)=0
  · obtain ⟨ht,hg,_⟩ := r.flat_case h
    refine .inl ⟨ht,hg,classify_static r h,fun hu => ?_⟩
    obtain ⟨hd,-,he,hN⟩ := r.flat_high h hu
    exact ⟨hd,he,hN⟩
  obtain ⟨Q,he,hq,ht⟩ := r.driver
  exact .inr ⟨Q,fun hz => h (by rw [he,hz,mul_zero]),he,hq,ht⟩

def differential (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      shape a b r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V)) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32))

theorem differential_of_candidate {a b : ℕ} (hc : Candidate a b) (hp : Covered a b) :
    differential a b := by
  obtain ⟨V,hV,c,r,-,-,he⟩ := common_of_candidate hc hp
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,⟨r.top_const,?_⟩,r.all_tests,split_all r,he⟩
  rcases r.cases with ⟨h,_⟩|⟨h,_⟩
  · exact .inl ⟨h,r.separate_shape hp h⟩
  exact .inr ⟨h,r.collision_shape h⟩

end LastGate
open LastGate

theorem strict_flow (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    differential 10 17 ∨ differential 11 16 ∨ differential 12 14 ∨ differential 13 13 := by
  rcases strict_four p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl (differential_of_candidate h (.inl ⟨rfl,rfl⟩))
  · exact .inr (.inl (differential_of_candidate h (.inr (.inl ⟨rfl,rfl⟩))))
  · exact .inr (.inr (.inl (differential_of_candidate h (.inr (.inr (.inl ⟨rfl,rfl⟩))))))
  · exact .inr (.inr (.inr (differential_of_candidate h (.inr (.inr (.inr ⟨rfl,rfl⟩))))))

end MF01
