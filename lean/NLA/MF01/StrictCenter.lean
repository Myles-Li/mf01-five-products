import NLA.MF01.StrictFlow
import NLA.MF01.LastNormalize

/-! Centered sextic alternatives for all four groups. When θ ≠ 0 the
sextic is determined, up to the specified dilation, by three coefficients.
When θ = 0 the differential dichotomy is fully classified. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate
open Depressed

variable {a b : ℕ} {F : Type*} [Field F]

def sextic (r : Core F a b) : Prop :=
  r.top.natDegree≤6 →
    (r.θ=0 ∧ r.gap.coeff 0=0 ∧
      ((∃ N, r.top=N^2) ∨ ∃ t N, r.d^2≠4*t ∧ r.top=short r.d t*N^2)) ∨
    (r.θ=0 ∧ r.gap.coeff 0≠0 ∧ 2*center r=r.d ∧ (M r).comp (-X)=M r ∧
      (U r).coeff 3=0 ∧ (U r).coeff 5=0 ∧
      (U r).coeff 6= -4*(U r).coeff 2*(U r).coeff 4-2*((U r).coeff 2)^3 ∧
      (r.d=1 → b<16)) ∨
    (r.θ≠0 ∧ r.gap.coeff 0≠0 ∧
      let w := r.gap.coeff 0/r.θ
      let i := (U r).coeff 2/w^2
      let j := (U r).coeff 3/w^3
      let k := (U r).coeff 4/w^4
      w≠0 ∧ Coupled (input3 i j k) (U r) w 1 ∧ triTests i j k (lam r/w^13) (r.θ/w^19))

theorem classify_sextic {V : ValuationSubring AlgClosureReal}
    [CharP (ResidueField V) 13] (r : Core (ResidueField V) a b) : sextic r := by
  intro hu
  by_cases ht : r.θ=0
  · by_cases hg : r.gap.coeff 0=0
    · obtain ⟨k,hk⟩ := r.still_square hu ht hg
      obtain ⟨t,he⟩ := Hermite19.Pure.residue_power k (by decide : 13≠0)
      rw [← he] at hk
      refine .inl ⟨ht,hg,?_⟩
      rcases static_squares hk with ⟨-,hN⟩|⟨hne,N,hN⟩
      · exact .inl hN
      exact .inr ⟨t,N,hne,hN⟩
    obtain ⟨hc,he,h3,h5,h6⟩ := midpoint r hu ht hg
    exact .inr (.inl ⟨ht,hg,hc,he,h3,h5,h6,
      fun hd => lt_of_not_ge (fun hb => hg (triple_forces_zero r hu ht hd hb))⟩)
  have h := data r hu
  have hg := h.no_zero_gap ht
  have hh := h.normalized ht
  rw [gap_const] at hg hh
  exact .inr (.inr ⟨ht,hg,hh⟩)

def CenterCase (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      shape a b r.top r.d r.θ ∧ tests r.top r.d r.θ ∧ split13 r ∧ sextic r ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V)) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32))

theorem differential.center (h : differential a b) : CenterCase a b := by
  obtain ⟨V,hV,c,r,h1,h2,h3,h4⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  exact ⟨V,hV,c,r,h1,h2,h3,classify_sextic r,h4⟩

end LastGate
open LastGate

theorem strict_center (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    CenterCase 10 17 ∨ CenterCase 11 16 ∨ CenterCase 12 14 ∨ CenterCase 13 13 := by
  rcases strict_flow p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h.center
  · exact .inr (.inl h.center)
  · exact .inr (.inr (.inl h.center))
  · exact .inr (.inr (.inr h.center))

end MF01
