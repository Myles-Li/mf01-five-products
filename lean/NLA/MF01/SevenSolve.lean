import NLA.MF01.SevenSpecialSquare

/-! A nonzero coefficient in the ninth row, with the actual value of
the eliminated variable, or the explicit separated square. -/
open Polynomial
namespace MF01.Seven
open LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

def Solvable (U : F[X]) : Prop :=
  ∃ m : ℕ, Pivot U m ∧
    U.coeff m= -(((U+C (-(U.coeff m))*X^m)^10).coeff 9)/(10*(U^9).coeff (9-m))

theorem separated_or_solve (r : Core F a b) (hu : r.top.natDegree=7)
    (hp : Covered a b) (hb : 14≤b) : Solvable r.top ∨ SpecialSquare r := by
  rcases pivot_or_critical r.top with ⟨m,hm⟩|h
  · exact .inl ⟨m,hm,hm.fixes r.ninth⟩
  exact .inr (h.square hu hp hb)

theorem collision_solve (r : Core F a b) (hd : r.d=0) (hu : r.top.natDegree=7) :
    Solvable r.top := by
  rcases pivot_or_critical r.top with ⟨m,hm⟩|h
  · exact ⟨m,hm,hm.fixes r.ninth⟩
  exact (zero_ne_one (hd.symm.trans (h.separate hu))).elim

def Reduced (r : Core F a b) : Prop :=
  r.top.coeff 1≠0 ∧ Solvable r.top ∧
  ∃ s : Core F a b, s.d=0 ∧ s.top.natDegree=7 ∧ s.top.coeff 1=1 ∧
    s.top.coeff 7≠0 ∧ s.θ=r.θ*((r.top.coeff 1)⁻¹)^19 ∧
    (∀ i≤7, s.top.coeff i=r.top.coeff i*((r.top.coeff 1)⁻¹)^i) ∧
    Solvable s.top ∧ Chart.System s.top 0 s.θ

theorem reduced (r : Core F a b) (hd : r.d=0) (hu : r.top.natDegree=7) : Reduced r := by
  obtain ⟨s,h0,h7,h1,hn,ht,he⟩ := r.normalized_collision hd hu
  have hs := base_system s h7.le
  rw [h0,zero_pow (by decide : 13≠0)] at hs
  exact ⟨r.collision_first hd hu,collision_solve r hd hu,s,h0,h7,h1,hn,ht,he,
    collision_solve s h0 h7,hs⟩

end MF01.Seven
