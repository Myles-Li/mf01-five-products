import NLA.MF01.StrictCenter
import NLA.MF01.Exclude22

/-! Connect the exclusion of the distinct-value sextic to the original
program. The high-degree cases are kept with their valuation data. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
open Depressed

variable {a b : ℕ} {F : Type*} [Field F]

def sexticTypes (r : Core F a b) : Prop :=
  (r.gap.coeff 0=0 ∧
    ((∃ N, r.top=N^2) ∨ ∃ t N, r.d^2≠4*t ∧ r.top=short r.d t*N^2)) ∨
  (r.gap.coeff 0≠0 ∧ 2*center r=r.d ∧ (M r).comp (-X)=M r ∧
    (U r).coeff 3=0 ∧ (U r).coeff 5=0 ∧
    (U r).coeff 6= -4*(U r).coeff 2*(U r).coeff 4-2*((U r).coeff 2)^3 ∧
    (r.d=1 → b<16))

def restriction (r : Core F a b) : Prop :=
  (r.top.natDegree≤6 → r.θ=0 ∧ sexticTypes r) ∧
  (r.d=1 → r.θ≠0 → 7≤r.top.natDegree ∧ r.top.natDegree≤19-a ∧ a<13) ∧
  (r.d=0 → 6<r.top.natDegree → r.top.natDegree=7 ∧ a+b=26 ∧
    relative r.top (reflect 16 r.S)≠0)

theorem restrictions [CharP F 13] (r : Core F a b) (hp : Covered a b) (hs : sextic r) :
    restriction r := by
  unfold Covered Pair26 at hp
  refine ⟨?_,?_,?_⟩
  · intro hu
    have ht := r.sextic_zero hu
    refine ⟨ht,?_⟩
    rcases hs hu with ⟨-,h⟩|⟨-,h⟩|⟨hne,_⟩
    · exact .inl h
    · exact .inr h
    exact (hne ht).elim
  · intro hd hθ
    have hlow : 7≤r.top.natDegree := by
      by_contra! hl
      exact hθ (r.sextic_zero (by omega))
    obtain ⟨-,hx,-⟩ := r.cases.resolve_right
      (by rintro ⟨hz,-⟩;exact one_ne_zero (hd.symm.trans hz))
    have hub : r.top.natDegree≤9-(a-10) := rev_drop r.degree hx
    exact ⟨hlow,by omega,by omega⟩
  intro hd hn
  obtain ⟨-,hu,h27,-⟩ := r.collision_shape hd
  have hs : a+b=26 := by
    by_contra hh
    exact (not_le.mpr hn) (h27 (by omega))
  refine ⟨by omega,hs,fun he => ?_⟩
  exact zero_ne_one (hd.symm.trans (r.flat_high he hn).1)

def Filtered (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      shape a b r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ restriction r ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V)) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32))

theorem CenterCase.filter (h : CenterCase a b) (hp : Covered a b) : Filtered a b := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4,h5⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  exact ⟨V,hV,c,r,h1,h2,h3,restrictions r hp h4,h5⟩

end LastGate
open LastGate

theorem strict_sextic (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Filtered 10 17 ∨ Filtered 11 16 ∨ Filtered 12 14 ∨ Filtered 13 13 := by
  rcases strict_center p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl (h.filter (.inl ⟨rfl,rfl⟩))
  · exact .inr (.inl (h.filter (.inr (.inl ⟨rfl,rfl⟩))))
  · exact .inr (.inr (.inl (h.filter (.inr (.inr (.inl ⟨rfl,rfl⟩))))))
  · exact .inr (.inr (.inr (h.filter (.inr (.inr (.inr ⟨rfl,rfl⟩))))))

end MF01
